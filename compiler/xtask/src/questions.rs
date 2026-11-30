//! `cargo xtask questions`: one list of everything waiting on the owner,
//! written to `QUESTIONS.md` from the issues.
//!
//! An agent that has a question for the owner records it as an issue of
//! kind `decision`; this list is how the owner finds them all. It is
//! generated, so that it cannot disagree with the issues, and `cargo xtask
//! check` fails if the committed file is out of date.

use std::fs;
use std::path::Path;

struct Entry {
    name: String,
    title: String,
    kind: String,
    blocks: Option<String>,
    /// the first sentence of the first section
    gist: String,
    /// the heading of the first log entry
    raised: Option<String>,
}

/// The sentences of a paragraph.
fn sentences(paragraph: &str) -> Vec<String> {
    let text = paragraph.split_whitespace().collect::<Vec<_>>().join(" ");
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut start = 0;
    for (i, b) in bytes.iter().enumerate() {
        // a sentence ends at `.` or `?`, perhaps inside a quotation, before
        // a space and a capital or a mark
        let mut j = i + 1;
        if !matches!(b, b'.' | b'?') {
            continue;
        }
        if bytes.get(j) == Some(&b'"') {
            j += 1;
        }
        if bytes.get(j) == Some(&b' ')
            && bytes
                .get(j + 1)
                .is_some_and(|c| c.is_ascii_uppercase() || matches!(c, b'`' | b'*' | b'"'))
        {
            out.push(text[start..j].to_string());
            start = j + 1;
        }
    }
    if start < text.len() {
        out.push(text[start..].to_string());
    }
    out
}

fn plain(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_alphanumeric())
        .flat_map(char::to_lowercase)
        .collect()
}

/// What the question is about, in a sentence or two: a sentence that
/// repeats the title is left out.
fn gist(paragraph: &str, title: &str) -> String {
    let mut out = String::new();
    for s in sentences(paragraph) {
        if out.is_empty() && plain(&s) == plain(title) {
            continue;
        }
        if !out.is_empty() && out.chars().count() + s.chars().count() > 300 {
            break;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(&s);
        if out.chars().count() >= 120 {
            break;
        }
    }
    if out.chars().count() > 400 {
        out = out.chars().take(397).collect::<String>() + "...";
    }
    out
}

fn entry(name: &str, text: &str) -> Entry {
    let issue = crate::repo::parse_issue(name, text);
    let mut gist = String::new();
    let gist_of = |p: &str, t: &str| -> String { self::gist(p, t) };
    let mut raised = None;
    let mut section = None::<String>;
    let mut paragraph = String::new();
    for line in text.lines() {
        if let Some(h) = line.strip_prefix("## ") {
            if section.is_some() && gist.is_empty() && !paragraph.trim().is_empty() {
                gist = gist_of(&paragraph, &issue.title);
            }
            paragraph.clear();
            section = Some(h.trim().to_string());
            continue;
        }
        if section.as_deref() == Some("Log") {
            if raised.is_none()
                && let Some(h) = line.strip_prefix("### ")
            {
                raised = Some(h.trim().to_string());
            }
            continue;
        }
        if section.is_some() && gist.is_empty() {
            let line = line.trim();
            let list_or_code =
                line.starts_with("- ") || line.starts_with("```") || line.starts_with('|');
            if line.is_empty() || (list_or_code && !paragraph.is_empty()) {
                if !paragraph.trim().is_empty() {
                    gist = gist_of(&paragraph, &issue.title);
                }
            } else if !list_or_code {
                paragraph.push(' ');
                paragraph.push_str(line);
            }
        }
    }
    if gist.is_empty() && !paragraph.trim().is_empty() {
        gist = gist_of(&paragraph, &issue.title);
    }
    Entry {
        name: name.to_string(),
        title: issue.title.clone(),
        kind: issue.fields.get("Kind").cloned().unwrap_or_default(),
        blocks: issue.fields.get("Blocks").cloned(),
        gist,
        raised,
    }
}

const SECTIONS: &[(&str, &str, &str)] = &[
    (
        "decision",
        "Decisions",
        "Questions only you can answer. Each issue has the options and what each costs.",
    ),
    (
        "soundness",
        "Soundness problems",
        "Programs accepted that should not be, or holes in the trust model. Each needs a decision on its fix.",
    ),
    (
        "design",
        "Design work with questions in it",
        "Pieces of design not yet done; the questions each must answer are listed in it.",
    ),
];

/// The text of `QUESTIONS.md` as the issues now stand.
pub fn render(root: &Path) -> String {
    let mut entries: Vec<Entry> = crate::repo::files(&root.join("issues"), "md")
        .iter()
        .filter(|p| p.file_name().is_some_and(|n| n != "README.md"))
        .filter_map(|p| {
            let name = p.file_stem()?.to_string_lossy().to_string();
            let text = fs::read_to_string(p).ok()?;
            let issue = crate::repo::parse_issue(&name, &text);
            (issue.fields.get("Status").map(String::as_str) == Some("open"))
                .then(|| entry(&name, &text))
        })
        .collect();
    // what blocks other work first, then by name
    entries.sort_by(|a, b| (a.blocks.is_none(), &a.name).cmp(&(b.blocks.is_none(), &b.name)));

    let mut out = String::from(
        "# Open questions for the owner\n\n\
         Everything waiting on an answer from the owner, from the open issues.\n\
         Generated by `cargo xtask questions`: do not edit it. `cargo xtask\n\
         check` fails when it is out of date. An agent with a question for the\n\
         owner records it as an issue of kind `decision` and regenerates this\n\
         file in the same pull request.\n",
    );
    for (kind, heading, about) in SECTIONS {
        let here: Vec<&Entry> = entries.iter().filter(|e| e.kind == *kind).collect();
        if here.is_empty() {
            continue;
        }
        out.push_str(&format!("\n## {heading} ({})\n\n{about}\n", here.len()));
        for e in here {
            out.push_str(&format!("\n### [{}](issues/{}.md)\n\n", e.title, e.name));
            if !e.gist.is_empty() {
                out.push_str(&e.gist);
                out.push('\n');
            }
            let mut meta = Vec::new();
            if let Some(b) = &e.blocks {
                meta.push(format!("**Blocks:** {b}"));
            }
            if let Some(r) = &e.raised {
                meta.push(format!("**Raised:** {r}"));
            }
            if !meta.is_empty() {
                out.push('\n');
                out.push_str(&meta.join(" · "));
                out.push('\n');
            }
        }
    }
    out
}

/// Write `QUESTIONS.md`.
pub fn write(root: &Path) -> bool {
    let text = render(root);
    match fs::write(root.join("QUESTIONS.md"), &text) {
        Ok(()) => {
            let n = text.matches("\n### ").count();
            println!("QUESTIONS.md: {n} open questions");
            true
        }
        Err(e) => {
            eprintln!("error: cannot write QUESTIONS.md: {e}");
            false
        }
    }
}
