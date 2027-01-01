//! Printing the diagnostics about the files of a program.
use proverb_resolve::File;
use proverb_syntax::{Diagnostic, SourceText, Tree};
use std::borrow::Borrow;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};

thread_local! {
    /// What was printed about files in [`once`].
    static PRINTED: RefCell<Option<HashSet<String>>> = const { RefCell::new(None) };
    /// The messages of this thread that wait in [`held`].
    static HELD: RefCell<Option<Vec<(bool, String)>>> = const { RefCell::new(None) };
}

/// Do a command that goes through the same files for more than one target,
/// and print each diagnostic about them once.
pub(crate) fn once<T>(command: impl FnOnce() -> T) -> T {
    struct Done;
    impl Drop for Done {
        fn drop(&mut self) {
            PRINTED.set(None);
        }
    }
    PRINTED.set(Some(HashSet::new()));
    let _done = Done;
    command()
}

/// Messages that were not printed yet.
#[must_use]
pub(crate) struct Held(Vec<(bool, String)>);

impl Held {
    pub(crate) fn print(self) {
        for (json, message) in self.0 {
            emit(json, message);
        }
    }
}

/// Do this and keep its messages back, while another thread still prints
/// what comes before them.
pub(crate) fn held<T>(work: impl FnOnce() -> T) -> (T, Held) {
    struct Done(Option<Vec<(bool, String)>>);
    impl Drop for Done {
        fn drop(&mut self) {
            HELD.set(self.0.take());
        }
    }
    let _before = Done(HELD.replace(Some(vec![])));
    let value = work();
    (value, Held(HELD.take().unwrap_or_default()))
}

/// How many warnings there are.
#[derive(Clone, Copy, Default)]
pub(crate) struct Warnings {
    pub all: usize,
    /// those that this command had not printed before
    pub new: usize,
}

impl std::ops::AddAssign for Warnings {
    fn add_assign(&mut self, more: Self) {
        self.all += more.all;
        self.new += more.new;
    }
}

/// Print a message and end its line, in one write.
pub(crate) fn emit(json: bool, mut message: String) {
    let message_held = HELD.with_borrow_mut(|held| match held {
        Some(held) => {
            held.push((json, std::mem::take(&mut message)));
            true
        }
        None => false,
    });
    if message_held {
        return;
    }
    message.push('\n');
    if json {
        print!("{message}");
    } else {
        eprint!("{message}");
    }
}

/// Print diagnostics about a program's files, and count the warnings among
/// them.
pub(crate) fn report<'d, F: Borrow<File>>(
    files: &[F],
    diagnostics: impl IntoIterator<Item = (usize, &'d Diagnostic)>,
    json: bool,
) -> usize {
    Reports::default().print(files, diagnostics, json).all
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
    /// What is printed, and whether it is a warning.
    messages: Vec<(String, bool)>,
}

impl Reports {
    /// Print the diagnostics, of which those about one file come together.
    pub(crate) fn print<'d, F: Borrow<File>>(
        &mut self,
        files: &[F],
        diagnostics: impl IntoIterator<Item = (usize, &'d Diagnostic)>,
        json: bool,
    ) -> Warnings {
        let names = |name: &str| files.iter().find_map(|f| f.borrow().text.invented(name));
        let mut old = std::mem::take(&mut self.0);
        let diagnostics: Vec<_> = diagnostics.into_iter().collect();
        let mut printed = PRINTED.take();
        let mut warnings = Warnings::default();
        let mut text = String::new();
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
            for (message, warning) in &report.messages {
                let warning = usize::from(*warning);
                warnings.all += warning;
                if let Some(printed) = &mut printed
                    && !printed.insert(message.clone())
                {
                    continue;
                }
                warnings.new += warning;
                if !text.is_empty() {
                    text.push('\n');
                }
                text += message;
            }
            self.0.insert(at, report);
        }
        PRINTED.set(printed);
        if !text.is_empty() {
            emit(json, text);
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
        for d in diagnostics {
            let message = if json {
                proverb_syntax::render_json(&source, d)
            } else {
                proverb_syntax::render_text(&source, d)
            };
            if printed.insert(message.clone()) {
                messages.push((message, d.is_warning()));
            }
        }
        Self {
            path: file.path.clone(),
            text: file.text.clone(),
            tree: file.parsed.tree.clone(),
            json,
            diagnostics: given,
            messages,
            names: asked.into_inner(),
        }
    }
}
