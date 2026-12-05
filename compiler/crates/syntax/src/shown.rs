//! How code that macros generated is shown: in the words of the source the
//! programmer wrote (RFC 0006, `design/diagnostics.md`).
//!
//! The compiler checks a file after its macro uses are expanded. Spans in
//! its diagnostics are positions in the expanded text. A [`Shown`] carries
//! the text as written and the maps, one per round of expansion, from each
//! expanded text to the one before it. A span inside code a macro
//! generated is shown at the use, with a note naming the macro; a span in
//! an argument, which is copied from the use, is shown where the argument
//! is written.

use crate::diag::{Diagnostic, Span};
use std::borrow::Cow;

/// The character that ends a name the compiler gave a variable of a
/// template or an import of a use, before the letters and number that make
/// the name distinct. The source a
/// macro is used in may not contain it, so no name written there can be one
/// of these; a message shows the name without it.
pub const GENERATED: char = '\u{A78F}';

/// A part of an expanded text and what it came from in the text before.
#[derive(Clone, Debug)]
pub struct Piece {
    /// where it is in the expanded text
    pub at: Span,
    /// where it came from in the text before expansion
    pub from: Span,
    /// whether it is a copy of what it came from, character for character
    pub exact: bool,
    /// the macro whose use generated it, if it is generated code
    pub generated_by: Option<String>,
}

/// One round of expansion: the pieces of the expanded text.
#[derive(Clone, Debug, Default)]
pub struct Round {
    pub pieces: Vec<Piece>,
}

impl Round {
    fn innermost(&self, s: Span) -> Option<&Piece> {
        self.pieces
            .iter()
            .filter(|p| p.at.start <= s.start && s.end <= p.at.end)
            // the smallest; of two the same size, a copy
            .min_by_key(|p| (p.at.end - p.at.start, !p.exact))
    }

    /// A span of the text before this round as a span of the expanded text:
    /// shifted, where it was copied; else the code that replaced it.
    pub fn forward(&self, s: Span) -> Span {
        let copied = self
            .pieces
            .iter()
            .filter(|p| p.exact && p.from.start <= s.start && s.end <= p.from.end)
            .min_by_key(|p| p.from.end - p.from.start);
        if let Some(p) = copied {
            let shift = |x: u32| p.at.start + (x - p.from.start);
            return Span::new(shift(s.start), shift(s.end));
        }
        self.pieces
            .iter()
            .filter(|p| !p.exact && p.from.start <= s.start && s.start <= p.from.end)
            .map(|p| p.at)
            .next()
            .unwrap_or(s)
    }

    /// A span of the expanded text as a span of the text before, and the
    /// macro that generated the code it is in, if it is in generated code.
    fn map(&self, s: Span) -> (Span, Option<&str>) {
        if let Some(p) = self.innermost(s) {
            return if p.exact {
                let shift = |x: u32| p.from.start + (x - p.at.start);
                (Span::new(shift(s.start), shift(s.end)), None)
            } else {
                (p.from, p.generated_by.as_deref())
            };
        }
        // a span across pieces: from where its start is to where its end is
        let (a, ga) = self.map(Span::at(s.start));
        let (b, gb) = self.map(Span::at(s.end));
        (Span::new(a.start.min(b.start), a.end.max(b.end)), ga.or(gb))
    }
}

/// The text of a file as it is written, and how its expanded text maps to
/// it.
#[derive(Clone, Debug)]
pub struct Shown {
    pub text: String,
    /// in the order the rounds were made: the first maps the first expanded
    /// text to `text`
    pub rounds: Vec<Round>,
}

impl Shown {
    /// A span of the last expanded text as a span of the written text, and
    /// the macro whose use generated it, if it is in generated code.
    pub fn span(&self, s: Span) -> (Span, Option<String>) {
        let mut at = s;
        let mut by = None;
        for round in self.rounds.iter().rev() {
            let (next, g) = round.map(at);
            if g.is_some() {
                by = g.map(str::to_string);
            }
            at = next;
        }
        (at, by)
    }

    fn exact(&self, s: Span) -> Option<Span> {
        let (at, by) = self.span(s);
        by.is_none().then_some(at)
    }

    /// The diagnostic with its spans in the written text.
    pub fn diagnostic(&self, d: &Diagnostic) -> Diagnostic {
        let mut d = d.clone();
        // a variable of a macro (`nꞏv`) that no name is found for is placed
        // where no template declaring it reaches (`macro.value.var`)
        let marker = format!("{GENERATED}v");
        let missing = d
            .message
            .strip_prefix("nothing named `")
            .and_then(|m| m.split('`').next())
            .and_then(|m| m.strip_suffix(marker.as_str()));
        if let Some(var) = missing.map(str::to_string) {
            let ended = d
                .secondary
                .iter()
                .any(|l| l.text.contains("scope has ended"));
            d.message = if ended {
                format!("`{var}` is placed outside the template that declares it")
            } else {
                format!("`{var}` is placed where it is not declared")
            };
        }
        let (primary, by) = self.span(d.primary.span);
        d.primary.span = primary;
        if let Some(name) = by {
            let note = if let Some(m) = name.strip_prefix('@') {
                format!("in the template of `{m}`, checked where the macro is declared")
            } else if let Some(said) = name.strip_prefix('!') {
                // a part of generated code with a note of its own
                said.to_string()
            } else {
                format!("this is in the code that `{name}!` generates for this use")
            };
            d.notes.insert(0, note);
        }
        for l in &mut d.secondary {
            l.span = self.span(l.span).0;
        }
        for h in &mut d.help {
            h.edits.retain_mut(|e| match self.exact(e.span) {
                Some(s) => {
                    e.span = s;
                    true
                }
                None => false,
            });
        }
        d
    }
}

/// A text with each name the compiler gave a template's variable written as
/// the name the template gave it.
pub fn shown_names(text: &str) -> Cow<'_, str> {
    if !text.contains(GENERATED) {
        return Cow::Borrowed(text);
    }
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == GENERATED {
            while chars.peek().is_some_and(char::is_ascii_alphanumeric) {
                chars.next();
            }
        } else {
            out.push(c);
        }
    }
    Cow::Owned(out)
}

/// The diagnostic with every name the compiler gave shown as written.
pub fn with_shown_names(d: &Diagnostic) -> Cow<'_, Diagnostic> {
    let any = |s: &str| s.contains(GENERATED);
    if !(any(&d.message)
        || any(&d.primary.text)
        || d.secondary.iter().any(|l| any(&l.text))
        || d.notes.iter().any(|n| any(n))
        || d.related.iter().any(|r| any(&r.label) || any(&r.text))
        || d.help.iter().any(|h| any(&h.text)))
    {
        return Cow::Borrowed(d);
    }
    let mut d = d.clone();
    let fix = |s: &mut String| *s = shown_names(s).into_owned();
    fix(&mut d.message);
    fix(&mut d.primary.text);
    d.secondary.iter_mut().for_each(|l| fix(&mut l.text));
    d.notes.iter_mut().for_each(fix);
    for r in &mut d.related {
        fix(&mut r.label);
        fix(&mut r.text);
    }
    d.help.iter_mut().for_each(|h| fix(&mut h.text));
    Cow::Owned(d)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_names_are_shown_as_written() {
        assert_eq!(shown_names("`x\u{A78F}12` was moved"), "`x` was moved");
        assert_eq!(shown_names("`base\u{A78F}d5()`"), "`base()`");
        assert_eq!(shown_names("plain"), "plain");
    }

    #[test]
    fn spans_map_through_rounds() {
        // written: "f(m!(a))"; expanded once: "f(((a) + 1))"
        let round = Round {
            pieces: vec![
                Piece {
                    at: Span::new(0, 2),
                    from: Span::new(0, 2),
                    exact: true,
                    generated_by: None,
                },
                Piece {
                    at: Span::new(2, 11),
                    from: Span::new(2, 7),
                    exact: false,
                    generated_by: Some("m".into()),
                },
                Piece {
                    at: Span::new(4, 5),
                    from: Span::new(5, 6),
                    exact: true,
                    generated_by: None,
                },
                Piece {
                    at: Span::new(11, 12),
                    from: Span::new(7, 8),
                    exact: true,
                    generated_by: None,
                },
            ],
        };
        let shown = Shown {
            text: "f(m!(a))".into(),
            rounds: vec![round],
        };
        assert_eq!(shown.span(Span::new(4, 5)), (Span::new(5, 6), None));
        assert_eq!(
            shown.span(Span::new(7, 8)),
            (Span::new(2, 7), Some("m".into()))
        );
        assert_eq!(shown.span(Span::new(0, 1)), (Span::new(0, 1), None));
    }
}
