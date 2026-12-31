//! Source names and declaration documentation for printers.
use std::collections::HashSet;

/// Convert a source spelling to an ASCII stem suitable in an identifier.
/// Printers choose their own prefixes and reserved identifiers.
pub fn stem(source: &str) -> String {
    let mut out = String::new();
    for c in source.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else if !out.ends_with('_') && !out.is_empty() {
            out.push('_');
        }
    }
    out.truncate(out.trim_end_matches('_').len());
    if out.is_empty() {
        out.push_str("value");
    }
    if out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert_str(0, "n_");
    }
    out
}

/// Allocate names in declaration order, with a caller-provided fallback for
/// target-language reservations. Iteration order never affects the result.
#[derive(Default)]
pub struct Scope {
    used: HashSet<String>,
}

impl Scope {
    pub fn choose(&mut self, preferred: String, fallback: impl FnOnce() -> String) -> String {
        if self.used.insert(preferred.clone()) {
            return preferred;
        }
        let base = fallback();
        if self.used.insert(base.clone()) {
            return base;
        }
        for n in 2.. {
            let candidate = format!("{base}_{n}");
            if self.used.insert(candidate.clone()) {
                return candidate;
            }
        }
        unreachable!()
    }
}

/// Find the final part of a qualified declaration name, ignoring paths
/// inside instance arguments.
pub fn leaf(path: &str) -> &str {
    let mut depth = 0usize;
    let mut last = 0;
    for (i, c) in path.char_indices() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth = depth.saturating_sub(1),
            ':' if depth == 0 => last = i + 1,
            _ => (),
        }
    }
    &path[last..]
}

/// Remove instance arguments after a declaration name while retaining
/// arguments in enclosing types.
pub fn declaration_path(path: &str) -> &str {
    let last = leaf(path);
    let head = path.len() - last.len();
    &path[..head + last.find('<').unwrap_or(last.len())]
}

/// A portable file stem for a module. Keep package and nested module paths
/// distinct even on filesystems that ignore case.
#[derive(Default)]
pub struct ModuleFiles {
    names: std::collections::BTreeMap<Vec<String>, String>,
    taken: Scope,
}
impl ModuleFiles {
    pub fn file(&mut self, path: &[String]) -> &str {
        self.names.entry(path.to_vec()).or_insert_with(|| {
            let mut preferred = stem(&path.join("_")).to_ascii_lowercase();
            preferred.truncate(120);
            let candidate = format!("module_{preferred}");
            self.taken
                .choose(candidate.clone(), || format!("{candidate}_2"))
        })
    }
}

use proverb_syntax::{Kind, Node, SourceText, Span};

#[derive(Default)]
pub struct Documentation {
    pub comments: Vec<String>,
    pub needs: Vec<String>,
    pub gives: Vec<String>,
}

/// Comments from the written file. Module selection and expansion may
/// retain a declaration's coordinates after discarding its comment tokens.
pub struct Comments<'a> {
    written: &'a str,
    spans: Vec<Span>,
}

impl<'a> Comments<'a> {
    pub fn of(text: &'a SourceText) -> Option<Self> {
        let written = text.physical()?;
        let spans = proverb_syntax::lex::lex(written).comments;
        Some(Self { written, spans })
    }

    fn above(&self, start: u32) -> Vec<String> {
        let mut at = start as usize;
        let above = self.spans.partition_point(|c| c.end as usize <= at);
        let mut lines = Vec::new();
        for c in self.spans[..above].iter().rev() {
            let (start, end) = (c.start as usize, c.end as usize);
            let Some(gap) = self.written.get(end..at) else {
                break;
            };
            let comment = &self.written[start..end];
            if !gap.trim().is_empty()
                || gap.bytes().filter(|&b| b == b'\n').count() > 1
                || comment.starts_with("//!")
                || comment.starts_with("//~")
            {
                break;
            }
            // A comment after code on the previous line belongs to that line.
            let line_start = self.written[..start].rfind('\n').map_or(0, |i| i + 1);
            if !self.written[line_start..start].trim().is_empty() {
                break;
            }
            lines.push(comment.trim_start_matches('/').trim_start().to_owned());
            at = start;
        }
        lines.reverse();
        lines
    }
}

impl Documentation {
    pub fn of(node: Node<'_>, text: &SourceText, comments: Option<&Comments<'_>>) -> Self {
        let span = node.span();
        let written = text.map().map_or(span, |map| map.shown(span));
        Self {
            comments: comments.map_or_else(Vec::new, |comments| comments.above(written.start)),
            needs: propositions(node, text, Kind::Needs),
            gives: propositions(node, text, Kind::Gives),
        }
    }
}

fn propositions(node: Node<'_>, text: &SourceText, kind: Kind) -> Vec<String> {
    node.child(kind)
        .into_iter()
        .flat_map(Node::children)
        .filter_map(|item| item.child(Kind::ProofType))
        .filter_map(|proof| {
            let text = proof.text(text).strip_prefix('@')?.trim_start();
            Some(text.strip_prefix('(')?.strip_suffix(')')?.trim().to_owned())
        })
        .collect()
}

/// Find the innermost known module containing a declaration. The caller
/// supplies its actual module index, so a method's receiver or an impl
/// segment does not get mistaken for a module.
pub fn containing_module<T>(name: &str, mut find: impl FnMut(&str) -> Option<T>) -> Option<T> {
    let mut path = declaration_path(name);
    while let Some((parent, _)) = path.rsplit_once("::") {
        if let Some(found) = find(parent) {
            return Some(found);
        }
        path = parent;
    }
    None
}
