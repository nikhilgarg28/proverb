//! Where a rewritten text stands in the text as written.
//!
//! A pass may rewrite a file before it is checked, as the expansion of
//! closures does. Every later stage then speaks of positions and names in
//! the rewritten text, and only the rendering of a diagnostic translates
//! them, so a program without errors never pays for a lookup.

use crate::Span;

/// Where one stretch of the rewritten text comes from.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Run {
    pub at: Span,
    pub from: Span,
    /// Whether the stretch is a copy of `from`, byte for byte. Otherwise
    /// the compiler made it, and it is shown as all of `from`.
    pub copied: bool,
}

impl Run {
    /// A copy of `from`, which starts at `at`.
    pub fn copy(at: u32, from: Span) -> Self {
        let at = Span::new(at, at + (from.end - from.start));
        let copied = true;
        Self { at, from, copied }
    }

    /// The part of `from` that the bytes `start..end` stand for. White
    /// space after a run belongs to it.
    fn part(&self, start: u32, end: u32) -> Span {
        if !self.copied {
            return self.from;
        }
        let place =
            |at: u32| self.from.start + at.clamp(self.at.start, self.at.end) - self.at.start;
        Span::new(place(start), place(end))
    }

    /// The run in a longer text that has this one `by` bytes in.
    pub fn moved(self, by: u32) -> Self {
        Self {
            at: self.at.moved(by),
            ..self
        }
    }
}

/// A name that the compiler made up: where the rewritten text spells it, and
/// the source it is shown as.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Invented {
    pub at: Span,
    pub from: Span,
    /// A captured receiver keeps the borrow that `self` denotes.
    pub captured_self: bool,
}

impl Invented {
    /// What an invented name has, after `_` in one that may stay unused.
    /// The names of a library's closure types start with `$` instead.
    pub const MARK: &str = "Proverb";

    /// The words of a text that have the mark.
    pub fn words(text: &str) -> impl Iterator<Item = &str> {
        text.match_indices(Self::MARK).map(|(at, _)| {
            let start = at - usize::from(text[..at].ends_with('_'));
            let end = text[at..].find(|c: char| !c.is_alphanumeric() && c != '_');
            &text[start..end.map_or(text.len(), |n| at + n)]
        })
    }

    /// Whether a name is spelled as every invented one is, so that a
    /// message without such a word is not looked at twice.
    pub fn spelled(name: &str) -> bool {
        name.strip_prefix('_')
            .unwrap_or(name)
            .starts_with(Self::MARK)
            || name.starts_with('$')
    }

    /// The name in a longer text that has this one `by` bytes in.
    pub fn moved(self, by: u32) -> Self {
        Self {
            at: self.at.moved(by),
            ..self
        }
    }

    /// The source in one line, shortened as a reader would quote it.
    pub fn quoted(&self, written: &str) -> String {
        const WIDTH: usize = 40;
        let source = written
            .get(self.from.start as usize..self.from.end as usize)
            .unwrap_or_default();
        let mut line = String::new();
        for word in source.split_whitespace() {
            if !line.is_empty() {
                if line.chars().count() + word.chars().count() >= WIDTH {
                    line.push_str(" ..");
                    break;
                }
                line.push(' ');
            }
            line.push_str(word);
        }
        line
    }
}

#[derive(Clone, PartialEq, Eq, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct SourceMap {
    /// In the order of the rewritten text. They do not overlap, and a
    /// position between two belongs to the one before it.
    runs: Vec<Run>,
    /// In the same order.
    names: Vec<Invented>,
}

impl SourceMap {
    /// Runs and names in the order of the rewritten text.
    pub fn new(runs: Vec<Run>, names: Vec<Invented>) -> Self {
        debug_assert!(names.is_sorted_by(|a, b| a.at.end <= b.at.start));
        debug_assert!(runs.is_sorted_by(|a, b| a.at.end <= b.at.start));
        debug_assert!((runs.iter()).all(|r| !r.copied || *r == Run::copy(r.at.start, r.from)));
        Self { runs, names }
    }

    /// The map of a text that holds whole pieces of the original, from
    /// where each starts in the one and in the other.
    pub fn of_pieces(pieces: &[(u32, u32)], len: u32) -> Self {
        let ends = pieces.iter().skip(1).map(|p| p.0).chain([len]);
        let run = |(&(at, from), end): (&(u32, u32), u32)| {
            Run::copy(at, Span::new(from, from + (end - at)))
        };
        Self::new(pieces.iter().zip(ends).map(run).collect(), Vec::new())
    }

    pub fn names(&self) -> &[Invented] {
        &self.names
    }

    /// The last run that starts at a position or before it.
    fn index(&self, at: u32) -> Option<usize> {
        self.runs
            .partition_point(|r| r.at.start <= at)
            .checked_sub(1)
    }

    /// The first and the last run that a span holds a part of. Between two
    /// runs is the end of a copy, rather than the start of what was made.
    fn runs(&self, span: Span) -> Option<&[Run]> {
        let first = self.index(span.start)?;
        if span.start < span.end {
            let last = self.index(span.end - 1)?;
            return Some(&self.runs[first..=last]);
        }
        let before = first.checked_sub(1).filter(|&i| {
            let r = &self.runs[i];
            !self.runs[first].copied && r.copied && r.at.end == span.start
        });
        let at = before.unwrap_or(first);
        Some(&self.runs[at..=at])
    }

    /// The written source that a place in the rewritten text stands for.
    pub fn shown(&self, span: Span) -> Span {
        let Some(runs) = self.runs(span) else {
            return Span::at(self.runs.first().map_or(0, |r| r.from.start));
        };
        let parts = [runs.first(), runs.last()].into_iter().flatten();
        let parts = parts.map(|r| r.part(span.start, span.end));
        parts
            .reduce(|a, b| Span::new(a.start.min(b.start), a.end.max(b.end)))
            .expect("a span has a first run")
    }

    /// The written source that an edit of the rewritten text replaces, if
    /// the same edit can be made there: nothing in the span was made by the
    /// compiler or brought together from different places.
    pub fn editable(&self, span: Span, written: &str) -> Option<Span> {
        let runs = self.runs(span)?;
        let joined = runs.windows(2).all(|w| {
            let between = written.get(w[0].from.end as usize..w[1].from.start as usize);
            between.is_some_and(|s| s.trim().is_empty())
        });
        let whole = span.end <= runs.last()?.at.end;
        (joined && whole && runs.iter().all(|r| r.copied)).then(|| self.shown(span))
    }

    /// The map of a text rewritten twice, where this map leads to the text
    /// that `earlier` maps.
    pub fn after(&self, earlier: &Self) -> Self {
        let mut map = Self {
            runs: Vec::with_capacity(self.runs.len()),
            names: Vec::with_capacity(self.names.len() + earlier.names.len()),
        };
        for run in &self.runs {
            if run.copied {
                map.extend(earlier, run.from, run.at.start, Some)
                    .expect("every place stays");
            } else {
                let from = earlier.shown(run.from);
                map.push(Run { from, ..*run });
            }
        }
        map.names.extend(self.names.iter().map(|n| Invented {
            from: earlier.shown(n.from),
            ..*n
        }));
        map.names.sort_by_key(|n| n.at.start);
        map
    }

    /// Add a run after the others. One that goes on where the last one ends
    /// in both texts becomes a part of it.
    pub fn push(&mut self, run: Run) {
        if let Some(last) = self.runs.last_mut()
            && last.copied
            && run.copied
            && (last.at.end, last.from.end) == (run.at.start, run.from.start)
        {
            (last.at.end, last.from.end) = (run.at.end, run.from.end);
        } else {
            debug_assert!(self.runs.last().is_none_or(|r| r.at.end <= run.at.start));
            self.runs.push(run);
        }
    }

    /// Add what `other` knows of the bytes at `part` of its text, which this
    /// text has at `at`, after all it has so far. The source that `other`
    /// leads to stands at `place` of where it stood. None if some of it has
    /// no place.
    pub fn extend(
        &mut self,
        other: &Self,
        part: Span,
        at: u32,
        place: impl Fn(Span) -> Option<Span>,
    ) -> Option<()> {
        let here = |span: Span| Run::copy(span.start - part.start + at, span).at;
        let first = other.index(part.start).unwrap_or(0);
        for run in &other.runs[first..] {
            if run.at.start >= part.end {
                break;
            }
            let start = run.at.start.max(part.start);
            let end = run.at.end.min(part.end);
            if start < end {
                self.push(Run {
                    at: here(Span::new(start, end)),
                    from: place(run.part(start, end))?,
                    copied: run.copied,
                });
            }
        }
        for name in other.names_in(part) {
            self.names.push(Invented {
                at: here(name.at),
                from: place(name.from)?,
                ..*name
            });
        }
        Some(())
    }

    /// The invented names that a part of the rewritten text spells.
    pub fn names_in(&self, part: Span) -> &[Invented] {
        let before = |at: u32| self.names.partition_point(|n| n.at.start < at);
        &self.names[before(part.start)..before(part.end)]
    }

    /// Whether the binding at `at` is a borrow that only the compiler
    /// wrote, so the code using the name means the place.
    pub fn names_place(&self, at: Span) -> bool {
        self.names_in(at)
            .iter()
            .any(|n| n.at == at && !n.captured_self)
    }
}

/// How runs of a map grew since it was made, each by edits of the copied
/// source in it that the written text got too. An edit costs nothing in the
/// size of the file, and only a diagnostic asks where all runs are now.
#[derive(Clone, Default)]
pub struct Growth(Vec<(usize, i64)>);

impl Growth {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Add an edit: `new` bytes instead of those at `old`, which the
    /// rewritten text has inside one run, before its end.
    pub fn add(&mut self, map: &SourceMap, old: Span, new: u32) -> Option<()> {
        let (mut start, mut end) = (i64::from(old.start), i64::from(old.end));
        let mut next = 0;
        for &(run, by) in &self.0 {
            if start < i64::from(map.runs[run].at.end) + by {
                break;
            }
            (start, end) = (start - by, end - by);
            next += 1;
        }
        // The run may be the next one that grew, or one before it.
        let grown = self.0.get(next).copied();
        let grown = grown.filter(|&(run, _)| start >= i64::from(map.runs[run].at.start));
        let (run, by) = grown.unwrap_or_else(|| {
            let run = map.runs.partition_point(|r| i64::from(r.at.end) <= start);
            (run, 0)
        });
        let at = map.runs.get(run).filter(|r| r.copied)?.at;
        if start < i64::from(at.start) || end > i64::from(at.end) + by {
            return None;
        }
        let by = by + i64::from(new) - (end - start);
        match grown {
            Some(_) => self.0[next] = (run, by),
            None => self.0.insert(next, (run, by)),
        }
        Some(())
    }

    /// The map of the texts as they are now.
    pub fn applied(&self, map: &SourceMap) -> SourceMap {
        // What follows a run moves with its end, in either text.
        let moves = |end: fn(&Run) -> u32| {
            let grown = self.0.iter().map(|&(run, by)| (end(&map.runs[run]), by));
            let mut grown: Vec<_> = grown.collect();
            grown.sort_by_key(|g| g.0);
            let mut sum = 0;
            for (_, by) in &mut grown {
                sum += *by;
                *by = sum;
            }
            move |span: Span| {
                let place = |p: u32| match grown.partition_point(|g| g.0 <= p) {
                    0 => p,
                    n => (i64::from(p) + grown[n - 1].1) as u32,
                };
                Span::new(place(span.start), place(span.end))
            }
        };
        let (at, from) = (moves(|r| r.at.end), moves(|r| r.from.end));
        let runs = map.runs.iter().map(|r| Run {
            at: at(r.at),
            from: from(r.from),
            copied: r.copied,
        });
        let names = map.names.iter().map(|n| Invented {
            at: at(n.at),
            from: from(n.from),
            ..*n
        });
        SourceMap::new(runs.collect(), names.collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const WRITTEN: &str = "let f = |x| x + 1; f(2)";

    fn span(text: &str, part: &str) -> Span {
        let at = text.find(part).expect(part) as u32;
        Span::new(at, at + part.len() as u32)
    }

    /// The map of `parts` in order: each is copied from where it stands in
    /// `written`, or made for another part of it.
    fn map(written: &str, parts: &[(&str, Option<&str>)]) -> (String, SourceMap) {
        let mut text = String::new();
        let mut runs = Vec::new();
        for (part, made_for) in parts {
            let at = text.len() as u32;
            text.push_str(part);
            runs.push(match made_for {
                None => Run::copy(at, span(written, part)),
                Some(from) => Run {
                    at: Span::new(at, text.len() as u32),
                    from: span(written, from),
                    copied: false,
                },
            });
        }
        (text, SourceMap::new(runs, Vec::new()))
    }

    fn lowered() -> (String, SourceMap) {
        let closure = Some("|x| x + 1");
        map(
            WRITTEN,
            &[
                ("let f = ", None),
                ("F {}", closure),
                ("; f", None),
                (".call", Some("f(2)")),
                ("(2)", None),
                (" fn call(", closure),
                ("x", None),
                (") { ", closure),
                ("x + 1", None),
                (" }", closure),
            ],
        )
    }

    fn shown<'a>(map: &SourceMap, written: &'a str, text: &str, part: &str) -> &'a str {
        let at = map.shown(span(text, part));
        &written[at.start as usize..at.end as usize]
    }

    #[test]
    fn a_place_is_shown_where_it_comes_from() {
        let (text, map) = lowered();
        for (place, expected) in [
            ("let f", "let f"),
            ("F {}", "|x| x + 1"),
            // a part of what was made stands for all of its source
            ("{}", "|x| x + 1"),
            ("(2)", "(2)"),
            ("x + 1", "x + 1"),
            ("+ 1", "+ 1"),
            // a span over several places covers them
            ("f.call(2)", "f(2)"),
            ("call(x) { x + 1 }", "|x| x + 1"),
        ] {
            assert_eq!(shown(&map, WRITTEN, &text, place), expected, "{place}");
        }
        // Something is missing at the end of what was copied, even where
        // generated code follows.
        let end = span(&text, "x + 1").end;
        assert_eq!(
            map.shown(Span::at(end)),
            Span::at(span(WRITTEN, "x + 1").end)
        );
        assert_eq!(map.shown(Span::at(0)), Span::at(0));
    }

    #[test]
    fn only_copied_source_can_be_edited() {
        let (text, map) = lowered();
        let edit = |part| map.editable(span(&text, part), WRITTEN);
        assert_eq!(edit("x + 1"), Some(span(WRITTEN, "x + 1")));
        assert_eq!(edit("(2)"), Some(span(WRITTEN, "(2)")));
        for made in ["F {}", "f.call(2)", "= F", "call", "x + 1 }"] {
            assert_eq!(edit(made), None, "{made}");
        }
        // Two tokens that only white space parted are still one place.
        let (text, map) = super::tests::map("a  /* x */ b c", &[("b", None), (" c", None)]);
        assert_eq!(
            map.editable(span(&text, "b c"), "a  /* x */ b c")
                .map(|s| s.start),
            Some(11)
        );
        let written = "a /* c */ b";
        let (text, map) = super::tests::map(written, &[("a", None), (" b", None)]);
        assert_eq!(map.editable(span(&text, "a b"), written), None);
    }

    #[test]
    fn a_second_rewriting_leads_back_to_the_file() {
        let (once, first) = lowered();
        let (twice, second) = map(
            &once,
            &[
                (" fn call(x) { x + 1 }", None),
                ("let f = F {}; ", None),
                ("G", Some("f.call(2)")),
            ],
        );
        let map = second.after(&first);
        for (place, expected) in [
            ("x + 1", "x + 1"),
            ("fn call", "|x| x + 1"),
            ("let f", "let f"),
            ("F {}", "|x| x + 1"),
            ("G", "f(2)"),
        ] {
            assert_eq!(shown(&map, WRITTEN, &twice, place), expected, "{place}");
        }
        let edit = map.editable(span(&twice, "x + 1"), WRITTEN);
        assert_eq!(edit, Some(span(WRITTEN, "x + 1")));
        assert_eq!(map.editable(span(&twice, "fn call"), WRITTEN), None);
    }

    #[test]
    fn edits_move_what_follows_them_in_both_texts() {
        let (mut text, map) = lowered();
        let mut written = WRITTEN.to_owned();
        let mut growth = Growth::default();
        // `2` stands before the closure's body in the rewritten text and
        // after it in the written one.
        for (old, new) in [
            ("2", "300"),
            ("let", "let mut"),
            ("300", "4000"),
            ("(4000)", "()"),
            ("()", "(5)"),
            ("mut f", "f"),
        ] {
            let added = growth.add(&map, span(&text, old), new.len() as u32);
            assert_eq!(added, Some(()), "{old}");
            text = text.replacen(old, new, 1);
            written = written.replacen(old, new, 1);
            let map = growth.applied(&map);
            for (place, expected) in [
                (new, new),
                ("F {}", "|x| x + 1"),
                ("x + 1", "x + 1"),
                ("; f", "; f"),
            ] {
                let shown = shown(&map, &written, &text, place);
                assert_eq!(shown, expected, "{new}: {place}");
            }
        }
        assert_eq!(growth.0.len(), 2);
        // Made source and more than one run have no such edit.
        for old in ["{}", "f = F", "= F"] {
            assert_eq!(growth.add(&map, span(&text, old), 0), None, "{old}");
        }
    }

    #[test]
    fn a_name_quotes_the_start_of_its_source() {
        let quoted = |written: &str| {
            let from = Span::new(0, written.len() as u32);
            let at = Span::at(0);
            Invented {
                at,
                from,
                captured_self: false,
            }
            .quoted(written)
        };
        assert_eq!(quoted("|x|\n    x + 1"), "|x| x + 1");
        let long = quoted("|x| {\n    let total = x + 1;\n    let twice = total + total;\n}");
        assert_eq!(long, "|x| { let total = x + 1; let twice = ..");
    }

    #[test]
    fn a_name_is_found_in_a_copy_of_a_copy() {
        let (at, from) = (Span::new(4, 12), Span::new(8, 11));
        let made = Run {
            at,
            from,
            copied: false,
        };
        let runs = vec![
            Run::copy(0, Span::new(0, 4)),
            made,
            Run::copy(12, Span::new(11, 20)),
        ];
        let first = SourceMap::new(
            runs,
            vec![Invented {
                at,
                from,
                captured_self: true,
            }],
        );
        // The second text has everything after a new start, twice.
        let whole = Span::new(0, 21);
        let runs = vec![Run::copy(5, whole), Run::copy(26, whole)];
        let twice = SourceMap::new(runs, Vec::new()).after(&first);
        let places = twice.names().iter().map(|n| (n.at.start, n.from));
        assert_eq!(places.collect::<Vec<_>>(), [(9, from), (30, from)]);
        assert!(twice.names().iter().all(|n| !twice.names_place(n.at)));
    }

    #[test]
    fn invented_names_are_whole_words() {
        let text = "fn a(_Proverb1: Proverb2<u32>) { x_Proverb3.y(Proverb4) }";
        let words: Vec<_> = Invented::words(text).collect();
        assert_eq!(words, ["_Proverb1", "Proverb2", "_Proverb3", "Proverb4"]);
    }
}
