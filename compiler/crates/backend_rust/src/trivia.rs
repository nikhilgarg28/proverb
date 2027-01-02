//! Keep comments in source order, including comments on erased declarations.
use crate::Note;
use proverb_syntax::Span;
use std::path::Path;

pub(super) struct Trivia<'s> {
    pub text: &'s str,
    pub spans: &'s [Span],
    pub path: &'s Path,
    pub notes: &'s mut Vec<Note>,
}

impl Trivia<'_> {
    pub fn note(&mut self, start: u32, reason: impl Into<String>) {
        self.notes.push(Note {
            file: self.path.to_owned(),
            line: self.text[..start as usize]
                .bytes()
                .filter(|&b| b == b'\n')
                .count()
                + 1,
            reason: reason.into(),
        });
    }

    fn paragraph(&self, at: u32, out: &mut String) {
        let prefix = &self.text[..at as usize];
        if !out.is_empty()
            && !out.ends_with("\n\n")
            && prefix
                .trim_end_matches([' ', '\t', '\r'])
                .strip_suffix('\n')
                .is_some_and(|s| s.trim_end_matches([' ', '\t', '\r']).ends_with('\n'))
        {
            out.push('\n');
        }
    }

    pub fn before(&mut self, at: u32, out: &mut String) {
        self.leading(at, out, false);
    }

    pub fn leading(&mut self, at: u32, out: &mut String, erased: bool) {
        while let Some((span, rest)) = self.spans.split_first()
            && span.end <= at
        {
            self.paragraph(span.start, out);
            let raw = &self.text[span.start as usize..span.end as usize];
            // A dangling doc comment would describe the next item or
            // make the file invalid if there is no next item.
            if erased
                && ((raw.starts_with("///") && !raw.starts_with("////"))
                    || (raw.starts_with("/**") && !raw.starts_with("/***") && raw != "/**/"))
            {
                self.note(
                    span.start,
                    "documentation of erased item kept as an ordinary comment",
                );
                out.push_str(&raw[..2]);
                out.push_str(&raw[3..]);
            } else {
                out.push_str(raw);
            }
            out.push('\n');
            self.spans = rest;
        }
        if at != u32::MAX {
            self.paragraph(at, out);
        }
    }

    pub fn erased(&mut self, end: u32, out: &mut String) {
        let start = out.len();
        self.finish(end, out, start);
        if out.len() == start + 1 {
            out.truncate(start);
        } else {
            self.note(
                end,
                "comment kept separately after erasing a proof statement",
            );
        }
    }

    /// The printer rebuilds expressions, so it may lose an internal
    /// punctuation anchor. Keep such comments next to the statement
    /// and report each move. A line-end comment stays on its own line.
    pub fn finish(&mut self, end: u32, out: &mut String, start: usize) {
        let mut cursor = end;
        let mut moved = String::new();
        while let Some((span, rest)) = self.spans.split_first() {
            let raw = &self.text[span.start as usize..span.end as usize];
            if span.end <= end {
                self.note(
                    span.start,
                    format!("comment moved before its statement: {raw}"),
                );
                moved.push_str(raw);
                moved.push('\n');
            } else {
                let gap = &self.text[cursor as usize..span.start as usize];
                if !gap.bytes().all(|b| matches!(b, b' ' | b'\t' | b';' | b',')) {
                    break;
                }
                out.push(' ');
                out.push_str(raw);
                cursor = span.end;
            }
            self.spans = rest;
        }
        if !moved.is_empty() {
            out.insert_str(start, &moved);
        }
        out.push('\n');
    }
}
