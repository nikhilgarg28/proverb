//! Format the original syntax before configuration selection or expansion.
mod document;
mod rules;

use proverb_syntax::{Diagnostic, Parsed, parse, parse_module};

#[derive(Debug, Default, Clone, Copy)]
pub enum SourceKind {
    #[default]
    Module,
    Loose,
}

impl SourceKind {
    pub fn parse(self, source: &str) -> Parsed {
        match self {
            Self::Module => parse_module(source),
            Self::Loose => parse(source),
        }
    }
}

#[derive(Debug)]
pub enum FormatError {
    Syntax(Vec<Diagnostic>),
    Preservation,
    Depth,
}

pub fn format_source(source: &str, mode: SourceKind) -> Result<String, FormatError> {
    let parsed = mode.parse(source);
    if !parsed.diags.is_empty() {
        return Err(FormatError::Syntax(parsed.diags));
    }
    let formatted = rules::format(source, &parsed)?;
    if formatted != source && !equivalent(source, &parsed, &formatted, &mode.parse(&formatted)) {
        return Err(FormatError::Preservation);
    }
    Ok(formatted)
}

// Compare the entire preorder tree including subtree boundaries. Token equality
// alone misses changes in the interpretation of adjacent punctuation.
fn equivalent(before: &str, a: &Parsed, after: &str, b: &Parsed) -> bool {
    fn shape<'a>(
        src: &'a str,
        parsed: &'a Parsed,
    ) -> impl Iterator<Item = (proverb_syntax::Kind, u32, Option<&'a str>)> {
        parsed
            .tree
            .all()
            .map(move |n| (n.kind(), n.end_index(), n.is_token().then(|| n.text(src))))
    }
    fn comments<'a>(
        src: &'a str,
        parsed: &'a Parsed,
    ) -> impl Iterator<Item = (usize, bool, &'a str)> {
        let mut tokens = parsed.tree.tokens().peekable();
        let (mut count, mut end) = (0, 0);
        parsed.comments.iter().map(move |s| {
            while let Some(t) = tokens.next_if(|t| t.end <= s.start) {
                count += 1;
                end = t.end as usize;
            }
            (
                count,
                count > 0 && !src[end..s.start as usize].contains('\n'),
                &src[s.start as usize..s.end as usize],
            )
        })
    }
    b.diags.is_empty()
        && shape(before, a).eq(shape(after, b))
        && comments(before, a).eq(comments(after, b))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rejects_changed_tokens_and_comment_attachment() {
        let a = "fn f() { 1 // hello\n}";
        for b in [
            "fn f() { 2 // hello\n}",
            "fn f() { 1\n// hello\n}",
            "fn f() { 1 }",
        ] {
            assert!(!equivalent(a, &parse(a), b, &parse(b)));
        }
    }
}
