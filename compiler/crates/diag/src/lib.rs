//! What a diagnostic is, and its two renderings.
//!
//! The standard is `design/diagnostics.md`: what is wrong in one line,
//! where, why the compiler believes it, and what to do. A diagnostic is
//! data; `render_text` is for people and `render_json` carries the same
//! content for tools.

use std::fmt::Write;

/// A range of bytes of one source file.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(start: u32, end: u32) -> Span {
        Span { start, end }
    }

    /// The empty span at a position: where something is missing.
    pub fn at(pos: u32) -> Span {
        Span {
            start: pos,
            end: pos,
        }
    }
}

/// A permanent diagnostic code: an error's is written `Pnnnn`, a
/// warning's `Wnnnn` (`Code::warning`). Each has a page in `diagnostics/`.
/// A warning rejects nothing: it does not change the exit status unless
/// the build asks for warnings to fail it.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
#[serde(transparent)]
pub struct Code(pub u16);

/// The bit that puts a code in the warning series.
const WARNING: u16 = 0x8000;

impl Code {
    /// The warning `Wnnnn`.
    pub const fn warning(n: u16) -> Code {
        Code(WARNING | n)
    }

    /// Whether this is a warning's code rather than an error's.
    pub const fn is_warning(self) -> bool {
        self.0 & WARNING != 0
    }

    /// How a diagnostic with this code is introduced: `error` or `warning`.
    pub const fn severity(self) -> &'static str {
        if self.is_warning() {
            "warning"
        } else {
            "error"
        }
    }
}

impl std::fmt::Display for Code {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.is_warning() {
            write!(f, "W{:04}", self.0 & !WARNING)
        } else {
            write!(f, "P{:04}", self.0)
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Label {
    pub span: Span,
    pub text: String,
}

/// A replacement of source text that a tool can apply.
#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Edit {
    pub span: Span,
    pub replacement: String,
}

#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Help {
    pub text: String,
    /// the change, when it is mechanical
    pub edits: Vec<Edit>,
}

/// A place in another file that bears on an error: where the thing the
/// error is about was declared. It carries the line it points into, so that
/// showing it needs nothing but itself.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Related {
    pub file: String,
    pub line: usize,
    pub column: usize,
    /// the source line
    pub text: String,
    /// the columns of the line that are marked
    pub from: usize,
    pub to: usize,
    pub label: String,
}

#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Diagnostic {
    pub code: Code,
    /// what is wrong, in one line
    pub message: String,
    /// where
    pub primary: Label,
    /// the other places that made it so
    pub secondary: Vec<Label>,
    /// places in other files
    pub related: Vec<Related>,
    pub notes: Vec<String>,
    /// what to do
    pub help: Vec<Help>,
}

impl Diagnostic {
    /// Whether this is a warning, which rejects nothing.
    pub fn is_warning(&self) -> bool {
        self.code.is_warning()
    }

    /// The same diagnostic with every place it marks in its own file moved.
    /// None if one of them has no new place.
    pub fn moved(&self, mut to: impl FnMut(Span) -> Option<Span>) -> Option<Self> {
        let mut d = self.clone();
        let labels = std::iter::once(&mut d.primary).chain(&mut d.secondary);
        let edits = d.help.iter_mut().flat_map(|help| &mut help.edits);
        for span in (labels.map(|l| &mut l.span)).chain(edits.map(|e| &mut e.span)) {
            *span = to(*span)?;
        }
        Some(d)
    }

    pub fn new(
        code: Code,
        message: impl Into<String>,
        span: Span,
        label: impl Into<String>,
    ) -> Self {
        Diagnostic {
            code,
            message: message.into(),
            primary: Label {
                span,
                text: label.into(),
            },
            secondary: Vec::new(),
            related: Vec::new(),
            notes: Vec::new(),
            help: Vec::new(),
        }
    }

    pub fn also(mut self, span: Span, text: impl Into<String>) -> Self {
        self.secondary.push(Label {
            span,
            text: text.into(),
        });
        self
    }

    /// A place in another file, or far off in this one, shown with its own
    /// line of source.
    pub fn related(mut self, src: &Source, span: Span, label: impl Into<String>) -> Self {
        let span = src.shown(span);
        let (line, column) = src.line_col(span.start);
        let text = src.line(line);
        let from = column - 1;
        let width = src.text[span.start as usize..(span.end as usize).min(src.text.len())]
            .lines()
            .next()
            .map_or(0, |l| l.chars().count());
        self.related.push(Related {
            file: src.name.to_string(),
            line,
            column,
            text: text.to_string(),
            from,
            to: from + width.max(1),
            label: label.into(),
        });
        self
    }

    pub fn note(mut self, text: impl Into<String>) -> Self {
        self.notes.push(text.into());
        self
    }

    pub fn help(mut self, text: impl Into<String>) -> Self {
        self.help.push(Help {
            text: text.into(),
            edits: Vec::new(),
        });
        self
    }

    /// Help whose change is mechanical: replace `span` by `replacement`.
    pub fn fix(
        mut self,
        text: impl Into<String>,
        span: Span,
        replacement: impl Into<String>,
    ) -> Self {
        self.help.push(Help {
            text: text.into(),
            edits: vec![Edit {
                span,
                replacement: replacement.into(),
            }],
        });
        self
    }
}

/// What the compiler generated into a file after its text as written,
/// such as the implementation a derive asks for, with the source each
/// generated item comes from. Generated text is never shown: a
/// diagnostic about it is shown at its origin.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Expansion {
    /// The length of the text as written. Every position past it is
    /// generated.
    pub written: u32,
    pub origins: Vec<Origin>,
}

/// One generated item: where it is, and the written source it comes from.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Origin {
    pub generated: Span,
    /// the request in the written text, such as a derive's bound
    pub at: Span,
    /// what was generated, in the program's words: "the `PartialEq`
    /// implementation derived for `Point`"
    pub what: String,
}

impl Expansion {
    /// The generated item that holds a position, if the position is
    /// generated.
    pub fn origin(&self, pos: u32) -> Option<&Origin> {
        if pos < self.written {
            return None;
        }
        self.origins
            .iter()
            .find(|o| o.generated.start <= pos && pos < o.generated.end)
            .or_else(|| self.origins.iter().rev().find(|o| o.generated.start <= pos))
    }

    /// The diagnostic with every generated place moved to the request
    /// it comes from, and a note naming what was generated. An edit of
    /// generated text is dropped: there is nothing written to change.
    pub fn anchor(&self, d: &Diagnostic) -> Diagnostic {
        let mut d = d.clone();
        let mut notes: Vec<String> = Vec::new();
        let mut place = |span: &mut Span| {
            if span.start < self.written {
                return;
            }
            match self.origin(span.start) {
                Some(o) => {
                    *span = o.at;
                    let note = format!("this is in {}", o.what);
                    if !notes.contains(&note) {
                        notes.push(note);
                    }
                }
                None => *span = Span::at(self.written),
            }
        };
        place(&mut d.primary.span);
        for l in &mut d.secondary {
            place(&mut l.span);
        }
        let written = self.written;
        for h in &mut d.help {
            h.edits.retain(|e| e.span.start < written);
        }
        notes.append(&mut d.notes);
        d.notes = notes;
        d
    }
}

/// A source file: its name, its text, and where its lines start.
pub struct Source<'a> {
    pub name: &'a str,
    pub text: &'a str,
    offsets: &'a [(u32, u32)],
    line_starts: Vec<u32>,
    expansion: Option<&'a Expansion>,
}

impl<'a> Source<'a> {
    /// A file with generated text after what was written: only the
    /// written text is shown.
    pub fn expanded(name: &'a str, text: &'a str, expansion: Option<&'a Expansion>) -> Source<'a> {
        let written = expansion.map_or(text.len(), |e| (e.written as usize).min(text.len()));
        Source {
            expansion,
            ..Source::new(name, &text[..written])
        }
    }

    /// The offsets pair the start of each selected declaration in
    /// the compact view and the original file. Anchor generated spans
    /// first, then move both endpoints into the physical file.
    pub fn projected(
        name: &'a str,
        text: &'a str,
        expansion: Option<&'a Expansion>,
        offsets: &'a [(u32, u32)],
    ) -> Self {
        Self {
            offsets,
            expansion,
            ..Self::new(name, text)
        }
    }

    fn physical(&self, span: Span) -> Span {
        let position = |at| {
            let end = self.offsets.partition_point(|&(compact, _)| compact <= at);
            self.offsets[..end]
                .last()
                .map_or(at, |&(compact, original)| original + (at - compact))
        };
        Span::new(position(span.start), position(span.end))
    }

    /// Where a place is shown: a generated one at its origin.
    pub fn shown(&self, span: Span) -> Span {
        self.physical(match self.expansion {
            Some(e) if span.start >= e.written => {
                e.origin(span.start).map_or(Span::at(e.written), |o| o.at)
            }
            _ => span,
        })
    }

    /// The diagnostic as it is shown: generated places at their origin.
    pub fn anchor<'d>(&self, d: &'d Diagnostic) -> std::borrow::Cow<'d, Diagnostic> {
        let mut d = match self.expansion {
            Some(e) => std::borrow::Cow::Owned(e.anchor(d)),
            None => std::borrow::Cow::Borrowed(d),
        };
        if !self.offsets.is_empty() {
            let d = d.to_mut();
            d.primary.span = self.physical(d.primary.span);
            for label in &mut d.secondary {
                label.span = self.physical(label.span)
            }
            for edit in d.help.iter_mut().flat_map(|help| &mut help.edits) {
                edit.span = self.physical(edit.span)
            }
        }
        d
    }

    pub fn new(name: &'a str, text: &'a str) -> Source<'a> {
        let mut line_starts = vec![0];
        line_starts.extend(
            text.bytes()
                .enumerate()
                .filter(|(_, b)| *b == b'\n')
                .map(|(i, _)| i as u32 + 1),
        );
        Source {
            name,
            text,
            line_starts,
            expansion: None,
            offsets: &[],
        }
    }

    /// The line and column of a position, both from 1. A column counts
    /// characters, not bytes.
    pub fn line_col(&self, pos: u32) -> (usize, usize) {
        let line = self.line_starts.partition_point(|s| *s <= pos) - 1;
        let start = self.line_starts[line] as usize;
        let pos = (pos as usize).min(self.text.len());
        let col = self.text.get(start..pos).map_or(0, |s| s.chars().count());
        (line + 1, col + 1)
    }

    /// The text of a line, numbered from 1, without its end.
    pub fn line(&self, line: usize) -> &'a str {
        let start = self.line_starts[line - 1] as usize;
        let end = self
            .line_starts
            .get(line)
            .map_or(self.text.len(), |e| *e as usize);
        self.text[start..end].trim_end_matches(['\n', '\r'])
    }

    fn line_start(&self, line: usize) -> u32 {
        self.line_starts[line - 1]
    }
}

/// A tab is drawn as one space, so that the marks beneath a line stand
/// under the characters they mark whatever the reader's tab width.
fn shown(line: &str) -> String {
    line.replace('\t', " ")
}

struct Mark<'d> {
    line: usize,
    /// columns from 0, in characters; `to` is past the last marked
    from: usize,
    to: usize,
    primary: bool,
    text: &'d str,
}

fn mark<'d>(src: &Source, label: &'d Label, primary: bool) -> Mark<'d> {
    let (line, col) = src.line_col(label.span.start);
    let text = src.line(line);
    let width = text.chars().count();
    let (end_line, end_col) = src.line_col(label.span.end);
    // a span that runs past its first line is marked to that line's end
    let to = if end_line == line { end_col - 1 } else { width };
    let from = col - 1;
    Mark {
        line,
        from,
        to: to.max(from + 1),
        primary,
        text: &label.text,
    }
}

/// The diagnostic as a person reads it.
pub fn render_text(src: &Source, d: &Diagnostic) -> String {
    let d = &*src.anchor(d);
    let mut out = String::new();
    let _ = writeln!(out, "{}[{}]: {}", d.code.severity(), d.code, d.message);

    let mut marks = vec![mark(src, &d.primary, true)];
    marks.extend(d.secondary.iter().map(|l| mark(src, l, false)));
    let primary_line = marks[0].line;
    // by line, and on one line from left to right
    marks.sort_by_key(|m| (m.line, m.from, !m.primary));

    let help_lines = d
        .help
        .iter()
        .flat_map(|h| &h.edits)
        .map(|e| src.line_col(e.span.start).0);
    let last = marks
        .iter()
        .map(|m| m.line)
        .chain(help_lines)
        .chain(d.related.iter().map(|r| r.line))
        .max()
        .unwrap_or(1);
    let gutter = last.to_string().len();
    let pad = " ".repeat(gutter);

    let (line, col) = src.line_col(d.primary.span.start);
    let _ = writeln!(out, "{pad}--> {}:{line}:{col}", src.name);
    let _ = writeln!(out, "{pad} |");
    let mut previous = None;
    let mut i = 0;
    while i < marks.len() {
        let line = marks[i].line;
        if previous.is_some_and(|p| line > p + 1) {
            let _ = writeln!(out, "...");
        }
        let _ = writeln!(out, "{line:>gutter$} | {}", shown(src.line(line)));
        while i < marks.len() && marks[i].line == line {
            let m = &marks[i];
            let sign = if m.primary { "^" } else { "-" };
            let _ = write!(
                out,
                "{pad} | {}{}",
                " ".repeat(m.from),
                sign.repeat(m.to - m.from)
            );
            if !m.text.is_empty() {
                let _ = write!(out, " {}", m.text);
            }
            out.push('\n');
            i += 1;
        }
        previous = Some(line);
    }
    let _ = primary_line;
    for rel in &d.related {
        let _ = writeln!(out, "{pad}::: {}:{}:{}", rel.file, rel.line, rel.column);
        let _ = writeln!(out, "{pad} |");
        let _ = writeln!(out, "{:>gutter$} | {}", rel.line, shown(&rel.text));
        let _ = writeln!(
            out,
            "{pad} | {}{} {}",
            " ".repeat(rel.from),
            "-".repeat(rel.to - rel.from),
            rel.label
        );
    }
    if !d.notes.is_empty() {
        let _ = writeln!(out, "{pad} |");
    }
    for note in &d.notes {
        let _ = writeln!(out, "{pad} = {note}");
    }
    for help in &d.help {
        let _ = writeln!(out, "help: {}", help.text);
        if help.edits.is_empty() {
            continue;
        }
        let _ = writeln!(out, "{pad} |");
        // each line an edit touches, as it reads once the edits are made
        let mut lines: Vec<usize> = help
            .edits
            .iter()
            .map(|e| src.line_col(e.span.start).0)
            .collect();
        lines.dedup();
        for line in lines {
            let start = src.line_start(line);
            let mut text = src.line(line).to_string();
            let mut edits: Vec<&Edit> = help
                .edits
                .iter()
                .filter(|e| src.line_col(e.span.start).0 == line)
                .collect();
            // from the right, so that earlier positions stay where they are
            edits.sort_by_key(|e| std::cmp::Reverse(e.span.start));
            for e in edits {
                let from = ((e.span.start - start) as usize).min(text.len());
                let to = ((e.span.end.max(e.span.start) - start) as usize).min(text.len());
                if text.is_char_boundary(from) && text.is_char_boundary(to) {
                    text.replace_range(from..to, &e.replacement);
                }
            }
            // an edit may add lines
            // (`split`, so that a line the edit empties is still shown)
            for (i, piece) in text.trim_end_matches('\n').split('\n').enumerate() {
                if i == 0 {
                    let _ = writeln!(out, "{line:>gutter$} | {}", shown(piece));
                } else {
                    let _ = writeln!(out, "{pad} | {}", shown(piece));
                }
            }
        }
    }
    out
}

fn json_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn json_span(out: &mut String, src: &Source, span: Span) {
    let (line, col) = src.line_col(span.start);
    let (end_line, end_col) = src.line_col(span.end);
    let _ = write!(
        out,
        "\"start\":{},\"end\":{},\"line\":{line},\"column\":{col},\"end_line\":{end_line},\"end_column\":{end_col}",
        span.start, span.end
    );
}

fn json_label(out: &mut String, src: &Source, l: &Label) {
    out.push('{');
    json_span(out, src, l.span);
    out.push_str(",\"label\":");
    json_str(out, &l.text);
    out.push('}');
}

/// The diagnostic as one JSON object on one line, with everything
/// `render_text` shows. Positions are bytes from 0; lines and columns are
/// from 1 and columns count characters.
pub fn render_json(src: &Source, d: &Diagnostic) -> String {
    let d = &*src.anchor(d);
    let mut out = String::from("{\"code\":");
    json_str(&mut out, &d.code.to_string());
    out.push_str(",\"severity\":");
    json_str(&mut out, d.code.severity());
    out.push_str(",\"message\":");
    json_str(&mut out, &d.message);
    out.push_str(",\"file\":");
    json_str(&mut out, src.name);
    out.push_str(",\"primary\":");
    json_label(&mut out, src, &d.primary);
    out.push_str(",\"secondary\":[");
    for (i, l) in d.secondary.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        json_label(&mut out, src, l);
    }
    out.push_str("],\"related\":[");
    for (i, rel) in d.related.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"file\":");
        json_str(&mut out, &rel.file);
        let _ = write!(
            out,
            ",\"line\":{},\"column\":{},\"label\":",
            rel.line, rel.column
        );
        json_str(&mut out, &rel.label);
        out.push('}');
    }
    out.push_str("],\"notes\":[");
    for (i, n) in d.notes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        json_str(&mut out, n);
    }
    out.push_str("],\"help\":[");
    for (i, h) in d.help.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"text\":");
        json_str(&mut out, &h.text);
        out.push_str(",\"edits\":[");
        for (j, e) in h.edits.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push('{');
            json_span(&mut out, src, e.span);
            out.push_str(",\"replacement\":");
            json_str(&mut out, &e.replacement);
            out.push('}');
        }
        out.push_str("]}");
    }
    out.push_str("]}");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_places_are_shown_at_their_origin() {
        let written = "#[derive(Eq)]\nstruct P {}\n";
        let text = format!("{written}impl Eq for P {{}}");
        let generated = Span::new(written.len() as u32, text.len() as u32);
        let expansion = Expansion {
            written: written.len() as u32,
            origins: vec![Origin {
                generated,
                at: Span::new(9, 11),
                what: "the `Eq` implementation derived for `P`".into(),
            }],
        };
        let inside = Span::new(generated.start + 5, generated.start + 7);
        let d = Diagnostic::new(Code(225), "no", inside, "here")
            .also(Span::new(0, 1), "written")
            .fix("change it", inside, "x")
            .fix("change this", Span::new(14, 20), "y");
        let source = Source::expanded("a.prvb", &text, Some(&expansion));
        assert_eq!(source.text, written);
        let shown = source.anchor(&d);
        assert_eq!(shown.primary.span, Span::new(9, 11));
        assert_eq!(shown.secondary[0].span, Span::new(0, 1));
        assert_eq!(
            shown.notes,
            ["this is in the `Eq` implementation derived for `P`"]
        );
        assert!(shown.help[0].edits.is_empty());
        assert_eq!(shown.help[1].edits.len(), 1);
        let rendered = render_text(&source, &d);
        assert!(rendered.contains("a.prvb:1:10"), "{rendered}");
        assert!(!rendered.contains("impl Eq"), "{rendered}");
        // without an expansion nothing moves
        let plain = Source::new("a.prvb", &text);
        assert_eq!(plain.anchor(&d).primary.span, inside);
    }
}
