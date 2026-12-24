//! Printing the diagnostics about the files of a program.
use proverb_resolve::File;
use proverb_syntax::{Diagnostic, SourceText, Tree};
use std::borrow::Borrow;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};

// The test frontend can finish before production verification. Only its
// coordinator renders diagnostics. Keep them private until production accepts.
#[derive(Default)]
pub(crate) struct Diagnostics(Vec<(bool, String)>);
thread_local! {
    static PENDING: RefCell<Option<Diagnostics>> = const { RefCell::new(None) };
}
impl Diagnostics {
    pub(crate) fn collect<T>(f: impl FnOnce() -> T) -> (T, Self) {
        assert!(PENDING.replace(Some(Self::default())).is_none());
        (f(), PENDING.take().unwrap())
    }
    pub(crate) fn publish(self) {
        for (json, message) in self.0 {
            emit(json, message);
        }
    }
}

/// Print a message and end its line, in one write.
pub(crate) fn emit(json: bool, mut message: String) {
    PENDING.with_borrow_mut(|pending| {
        if let Some(lines) = pending {
            lines.0.push((json, message));
            return;
        }
        message.push('\n');
        if json {
            print!("{message}");
        } else {
            eprint!("{message}");
        }
    });
}

/// Print diagnostics about a program's files, and count the warnings among
/// them.
pub(crate) fn report<'d, F: Borrow<File>>(
    files: &[F],
    diagnostics: impl IntoIterator<Item = (usize, &'d Diagnostic)>,
    json: bool,
) -> usize {
    Reports::default().print(files, diagnostics, json)
}

/// What a stage printed about each file of a program. A session keeps it, and
/// prints it again for a file that is the same and has the same diagnostics.
#[derive(Default)]
pub(crate) struct Reports(BTreeMap<usize, Report>);

struct Report {
    path: String,
    text: SourceText,
    tree: Tree,
    json: bool,
    diagnostics: Vec<Diagnostic>,
    /// The names of the diagnostics that were looked up in the files of the
    /// program, and what is shown for each.
    names: Vec<(String, Option<String>)>,
    message: String,
    warnings: usize,
}

impl Reports {
    /// Print the diagnostics, of which those about one file come together.
    pub(crate) fn print<'d, F: Borrow<File>>(
        &mut self,
        files: &[F],
        diagnostics: impl IntoIterator<Item = (usize, &'d Diagnostic)>,
        json: bool,
    ) -> usize {
        let names = |name: &str| files.iter().find_map(|f| f.borrow().text.invented(name));
        let mut old = std::mem::take(&mut self.0);
        let diagnostics: Vec<_> = diagnostics.into_iter().collect();
        let mut warnings = 0;
        let mut messages = String::new();
        for diagnostics in diagnostics.chunk_by(|a, b| a.0 == b.0) {
            let at = diagnostics[0].0;
            let file: &File = files[at].borrow();
            let of = || diagnostics.iter().map(|(_, d)| *d);
            let same = |old: &Report| {
                (old.path == file.path && old.json == json)
                    && old.text.same(&file.text)
                    && old.tree.shares_nodes(&file.parsed.tree)
                    && of().eq(&old.diagnostics)
                    && (old.names.iter()).all(|(name, shown)| names(name) == *shown)
            };
            let kept = old.remove(&at).filter(same);
            let report = kept.unwrap_or_else(|| Report::new(file, of().collect(), &names, json));
            warnings += report.warnings;
            if !messages.is_empty() {
                messages.push('\n');
            }
            messages += &report.message;
            self.0.insert(at, report);
        }
        if !messages.is_empty() {
            emit(json, messages);
        }
        warnings
    }
}

impl Report {
    /// Expanding closures copies some functions and moves what a closure
    /// holds, so a file it rewrote is reported in the order of its own
    /// lines, and what is reported again for a copy is left out.
    fn new(
        file: &File,
        mut diagnostics: Vec<&Diagnostic>,
        names: &dyn Fn(&str) -> Option<String>,
        json: bool,
    ) -> Self {
        let given = diagnostics.iter().map(|&d| d.clone()).collect();
        let asked = RefCell::new(vec![]);
        let names = |name: &str| {
            let shown = names(name);
            asked.borrow_mut().push((name.to_owned(), shown.clone()));
            shown
        };
        let source = file.source().naming(&names);
        if file.text.map().is_some() {
            diagnostics.sort_by_key(|d| {
                let at = d.primary.span;
                (source.shown(at).start, at.start)
            });
        }
        let mut printed = HashSet::new();
        let mut messages = vec![];
        let mut warnings = 0;
        for d in diagnostics {
            let message = if json {
                proverb_syntax::render_json(&source, d)
            } else {
                proverb_syntax::render_text(&source, d)
            };
            if printed.insert(message.clone()) {
                messages.push(message);
                warnings += usize::from(d.is_warning());
            }
        }
        Self {
            path: file.path.clone(),
            text: file.text.clone(),
            tree: file.parsed.tree.clone(),
            json,
            diagnostics: given,
            message: messages.join("\n"),
            warnings,
            names: asked.into_inner(),
        }
    }
}
