//! Expand callback literals before a target is checked. A session keeps the
//! last expansion and expands again only the functions that an edit reaches,
//! on what it keeps of name resolution and of type checking.
use super::{Options, Timings, callbacks};
use crate::pipeline::{Failure, Result};
use crate::testing::FileWrappers;
use proverb_resolve::organization::FileInput;
use proverb_resolve::{FileId, Inputs, ResolutionSession, Resolved};
use proverb_syntax::{Diagnostic, Kind, Node, Parsed, SourceText, Span};
use proverb_types::replay::ResidentBodies;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;
use std::time::{Duration, Instant};

mod live;
mod splice;

pub(super) use live::{Live, Outcome};

pub(super) enum Expanded {
    /// No callback literal is left to expand. The inputs are not resolved.
    Ready(Inputs),
    /// A callback is invalid. The diagnostics are in this resolution.
    Rejected(Box<Resolved>),
    /// The session came to one of these, and resolved it on the way.
    Resolved(Outcome),
}

/// The last expansion of a session's target. Expansion resolves and checks
/// the whole package to infer callback signatures, and it writes new trees.
/// A target whose files did not change gets its earlier trees back, which
/// every later stage then recognizes as unchanged.
#[derive(Default)]
pub(super) struct ExpansionSession(Option<Expansion>);

#[derive(Clone)]
struct Expansion {
    from: Inputs,
    from_wrappers: Arc<Vec<FileWrappers>>,
    to: Inputs,
    to_wrappers: Arc<Vec<FileWrappers>>,
    trace: Trace,
}

/// Where each declaration of a file that was rewritten started and where it
/// starts now, and last where its source ended. The generated items follow.
pub(super) type Places = Arc<Vec<(u32, u32)>>;

/// What an edit is compared with, to tell that it leaves an expansion alone.
#[derive(Clone, Default)]
pub(super) struct Trace {
    /// Those of each file that was rewritten.
    places: Vec<Option<Places>>,
    /// What each file has left of an earlier expansion. It stays until the
    /// functions are expanded again, so that an item which comes back is the
    /// one that it was for every later stage.
    left: Vec<Option<splice::Left>>,
    /// The names of functions whose callers are rewritten with them, or
    /// whose bodies are copied.
    names: Arc<HashSet<String>>,
    /// What each import alias can stand for, by the names in its path.
    aliases: Arc<HashMap<String, HashSet<String>>>,
}

impl Trace {
    pub(super) fn name(&mut self, name: &str) {
        if !self.names.contains(name) {
            Arc::make_mut(&mut self.names).insert(name.to_owned());
        }
    }

    /// Whether a name can be one of the functions that expansion treats
    /// together with their callers. An alias can stand for another alias.
    fn shares(&self, name: &str) -> bool {
        fn shares(trace: &Trace, name: &str, depth: usize) -> bool {
            trace.names.contains(name)
                || (trace.aliases.get(name)).is_some_and(|names| {
                    depth == 0 || names.iter().any(|name| shares(trace, name, depth - 1))
                })
        }
        shares(self, name, 8)
    }

    /// Whether a declaration can be expanded together with others: it has a
    /// callback type, or names something that is.
    fn joins<'t>(&self, item: Node<'t>, text: impl Fn(Node<'t>) -> &'t str) -> bool {
        let mut callbacks = item.callbacks();
        let mut names = item.subtree().filter(|n| n.kind() == Kind::Ident);
        callbacks.any(|n| n.kind() == Kind::ClosureType) || names.any(|n| self.shares(text(n)))
    }

    /// Record the import aliases of a file.
    fn alias(&mut self, file: &FileInput) {
        let (parsed, text) = (&file.parsed, &file.text);
        let uses = parsed.tree.root().children();
        let uses = uses.filter(|n| n.kind() == Kind::UseItem);
        let renames = |n: &Node<'_>| n.kind() == Kind::UseTree && n.child(Kind::As).is_some();
        for tree in uses.flat_map(Node::subtree).filter(renames) {
            let names = tree.children().filter(|n| n.kind() == Kind::Ident);
            let mut names = names.map(|n| n.text(text).to_owned()).collect::<Vec<_>>();
            if let Some(alias) = names.pop() {
                let aliases = Arc::make_mut(&mut self.aliases);
                aliases.entry(alias).or_default().extend(names);
            }
        }
    }

    /// The records of the package's files, in their order.
    pub(super) fn files(&mut self, files: usize) -> impl Iterator<Item = FileTrace<'_>> {
        if self.places.len() < files {
            self.places.resize(files, None);
            self.left.resize(files, None);
        }
        let files = self.places.iter_mut().zip(&mut self.left);
        files.map(|(places, left)| FileTrace { places, left })
    }

    /// Whether the function at `at` neither writes a callback nor names
    /// anything that expansion treats together with its callers. Nothing in
    /// its body is then read or changed by the expansion.
    fn ignores(&self, parsed: &Parsed, text: &SourceText, at: u32) -> Option<bool> {
        let (item, _) = parsed.tree.function_at(at)?;
        self.ignores_item(item, text)
    }

    fn ignores_item(&self, item: Node<'_>, text: &SourceText) -> Option<bool> {
        let span = item.span();
        let source = text.slice(span.start as usize..span.end as usize)?;
        if callbacks::crowds(source) {
            return Some(false);
        }
        let name = |n: Node<'_>| {
            let name = n.span().start - span.start..n.span().end - span.start;
            &source[name.start as usize..name.end as usize]
        };
        let mut names = item.subtree().filter(|n| n.kind() == Kind::Ident);
        Some(!splice::has_callbacks(item) && !names.any(|n| self.shares(name(n))))
    }
}

/// The record of one file.
pub(super) struct FileTrace<'a> {
    places: &'a mut Option<Places>,
    left: &'a mut Option<splice::Left>,
}

impl FileTrace<'_> {
    /// Record the file's declarations before its first rewriting.
    pub(super) fn begin(&mut self, tree: &proverb_syntax::Tree, len: usize) {
        self.places.get_or_insert_with(|| {
            let items = tree.root().children().flat_map(splice::declarations);
            let starts = items.map(|n| n.span().start).chain([len as u32]);
            Arc::new(starts.map(|at| (at, at)).collect())
        });
    }

    pub(super) fn moved(&mut self, translate: &dyn Fn(u32) -> u32) {
        for (_, at) in self.places.iter_mut().flat_map(Arc::make_mut) {
            *at = translate(*at);
        }
        if let Some(left) = &mut *self.left {
            left.moved(translate);
        }
    }

    /// Drop what was left of an earlier expansion where the file has it again
    /// by now, or all of it if nothing more is expanded in the file.
    pub(super) fn settle(&mut self, parsed: &mut Parsed, text: &mut SourceText) {
        let all = !parsed.tree.has_callbacks();
        self.drop_left(parsed, text, all);
    }

    /// Returns whether there was anything left.
    fn drop_left(&mut self, parsed: &mut Parsed, text: &mut SourceText, all: bool) -> bool {
        let start = self.places.as_ref().and_then(|places| places.last());
        let Some((left, &(_, start))) = self.left.take().zip(start) else {
            return false;
        };
        *self.left = left.settle(parsed, text, start, all);
        true
    }
}

/// Where the declarations start that are to be expanded again, by file.
type Open = BTreeMap<usize, HashSet<u32>>;

/// A file with declarations that changed or are to be expanded again.
struct Edited<'a> {
    old: splice::File<'a>,
    new: splice::File<'a>,
    /// The old file expanded.
    to: splice::File<'a>,
    changes: splice::Changes<'a>,
}

/// What an edit makes of the last expansion.
#[derive(Default)]
struct Step {
    /// The files that are other ones, by their slots. None for one that no
    /// expansion rewrites: it is as in the source.
    files: Vec<(usize, Option<Rewritten>)>,
    /// Those of them in which declarations changed.
    declared: Vec<usize>,
}

struct Rewritten {
    parsed: Parsed,
    text: SourceText,
    wrappers: FileWrappers,
    places: Places,
    left: Option<splice::Left>,
}

impl<'a> From<&'a Arc<FileInput>> for splice::File<'a> {
    fn from(file: &'a Arc<FileInput>) -> Self {
        let (parsed, text) = (&file.parsed, &file.text);
        Self { parsed, text }
    }
}

impl Expansion {
    /// Follow edits to the inputs. A function that writes a callback comes
    /// back as it is in the source, for another expansion of the result, if
    /// it changed or is in `open`.
    fn follow(&self, inputs: &Inputs, wrappers: &[FileWrappers], open: &Open) -> Option<Step> {
        if !self.from.same_places(inputs) || self.from_wrappers.len() != wrappers.len() {
            return None;
        }
        let mut step = Step::default();
        let none = HashSet::new();
        for (slot, (old, new)) in self.from.files.iter().zip(&*inputs.files).enumerate() {
            let open = open.get(&slot);
            let same = || old.text == new.text && same_parse(&old.parsed, &new.parsed);
            if open.is_none() && (Arc::ptr_eq(old, new) || same()) {
                if self.from_wrappers.get(slot) != wrappers.get(slot) {
                    return None;
                }
                continue;
            }
            let to = splice::File::from(&self.to.files[slot]);
            let (old, new) = (splice::File::from(old), splice::File::from(new));
            if open.is_none()
                && let Some(file) = self.edit(slot, old, new, to.text)
            {
                step.files.push((slot, file));
                continue;
            }
            let file = Edited {
                old,
                new,
                to,
                changes: splice::Changes::between(&self.trace, old, new, open.unwrap_or(&none))?,
            };
            let wrappers = wrappers.get(slot).map_or(&[][..], |file| file);
            let places = self.trace.places.get(slot).and_then(Option::as_ref);
            let rewritten = match places {
                Some(places) => Some(splice::splice(&file, places, wrappers)?),
                None => None,
            };
            step.files.push((slot, rewritten));
            step.declared.push(slot);
        }
        Some(step)
    }

    fn take(&mut self, step: Step, inputs: &Inputs, wrappers: &Arc<Vec<FileWrappers>>) {
        for slot in step.declared {
            self.trace.alias(&inputs.files[slot]);
        }
        let to = Arc::make_mut(&mut self.to.files).as_mut_slice();
        for (slot, (old, new)) in self.from.files.iter().zip(&*inputs.files).enumerate() {
            if Arc::ptr_eq(old, new) {
            } else if self.trace.places.get(slot).is_none_or(Option::is_none) {
                to[slot] = new.clone();
            } else if old.module != new.module {
                Arc::make_mut(&mut to[slot]).module = new.module.clone();
            }
        }
        if !step.files.is_empty() && !wrappers.is_empty() {
            let to = Arc::make_mut(&mut self.to_wrappers).as_mut_slice();
            for (slot, file) in &step.files {
                // The files of other packages follow, and have none.
                if let Some((to, source)) = to.get_mut(*slot).zip(wrappers.get(*slot)) {
                    let rewritten = file.as_ref().map(|file| &file.wrappers);
                    to.clone_from(rewritten.unwrap_or(source));
                }
            }
        }
        for (slot, file) in step.files {
            let Some(file) = file else { continue };
            let row = Arc::make_mut(&mut to[slot]);
            (row.parsed, row.text) = (file.parsed, file.text);
            let (places, left) = (&mut self.trace.places[slot], &mut self.trace.left[slot]);
            (*places, *left) = (Some(file.places), file.left);
            FileTrace { places, left }.settle(&mut row.parsed, &mut row.text);
        }
        (self.from, self.from_wrappers) = (inputs.clone(), wrappers.clone());
    }

    /// Follow an edit that stays inside the body of one function that the
    /// expansion ignores, before and after the edit. Every signature is as
    /// it was, so each other function expands as before.
    fn edit(
        &self,
        slot: usize,
        old: splice::File<'_>,
        new: splice::File<'_>,
        to_text: &SourceText,
    ) -> Option<Option<Rewritten>> {
        let (old, old_text) = (old.parsed, old.text);
        let (new, new_text) = (new.parsed, new.text);
        let edit = new_text.change_since(old_text)?;
        let at = u32::try_from(edit.start).ok()?;
        if !old.diags.is_empty()
            || !new.diags.is_empty()
            || !self.trace.ignores(old, old_text, at)?
            || !self.trace.ignores(new, new_text, at)?
        {
            return None;
        }
        // The declarations around the body are the same only if the tree
        // says so: it is the old one, or its revision in one function.
        let body = new.tree.body_since(&old.tree);
        let token = new.tree.edit_since(&old.tree);
        if body.is_none() && token.is_none() && !new.tree.shares_layout(&old.tree) {
            return None;
        }
        let Some(places) = self.trace.places.get(slot).and_then(Option::as_ref) else {
            return Some(None);
        };
        let mut to = self.to.files[slot].parsed.clone();
        let mut wrappers = self.to_wrappers.get(slot).cloned().unwrap_or_default();
        let mut places = places.clone();
        let next = places.partition_point(|&(start, _)| start <= at);
        let (start, now) = places[next.checked_sub(1)?];
        let by = i64::from(now) - i64::from(start);
        let grown = i64::try_from(new_text.len()).ok()? - i64::try_from(old_text.len()).ok()?;
        let end = usize::try_from(i64::try_from(edit.end).ok()? + grown).ok()?;
        let place = |at: usize| usize::try_from(i64::try_from(at).ok()? + by).ok();
        let text = to_text.splice_rewritten(
            &to.tree,
            place(edit.start)?..place(edit.end)?,
            new_text.slice(edit.start..end)?,
            new_text,
        )?;
        if body.is_some() || token.is_some() {
            let (tree, token) = match token {
                Some(token) => {
                    let token = token.moved(by)?;
                    (to.tree.project_edit(token)?, token)
                }
                None => {
                    let token = body?.bytes().moved(by)?;
                    (new.tree.project_body_by(&old.tree, &to.tree, by)?, token)
                }
            };
            let body = tree.body_since(&to.tree);
            if !wrappers.is_empty() {
                for wrapper in Arc::make_mut(&mut wrappers) {
                    wrapper.project(token, body);
                }
            }
            if let Some(ordinals) = &mut to.ordinals {
                for (start, _) in Arc::make_mut(ordinals) {
                    *start = token.span(proverb_syntax::Span::new(*start, *start)).start;
                }
            }
            to.tree = tree;
            for (from, to) in &mut Arc::make_mut(&mut places)[next..] {
                *from = u32::try_from(i64::from(*from) + grown).ok()?;
                *to = u32::try_from(i64::from(*to) + grown).ok()?;
            }
        }
        Some(Some(Rewritten {
            parsed: to,
            text,
            wrappers,
            places,
            left: None,
        }))
    }
}

fn same_parse(a: &Parsed, b: &Parsed) -> bool {
    a.tree.same_layout(&b.tree)
        && a.ordinals == b.ordinals
        && a.diags.is_empty()
        && b.diags.is_empty()
}

impl ExpansionSession {
    /// Where the last expansion put the declarations of each file, without
    /// an entry for one that it did not rewrite.
    pub(super) fn places(&self) -> Vec<Option<Places>> {
        self.0
            .as_ref()
            .map_or_else(Vec::new, |last| last.trace.places.clone())
    }

    /// Expand beside the shipped library, or follow the last expansion.
    pub(super) fn expand(
        &mut self,
        options: &Options,
        prefix: &proverb_sysroot::Prefix,
        mut live: Live<'_>,
        inputs: Inputs,
        wrappers: &mut Arc<Vec<FileWrappers>>,
        timings: &mut Timings,
    ) -> Result<Expanded> {
        if !requires_expansion(&inputs.files) {
            self.0 = None;
            return Ok(Expanded::Ready(inputs));
        }
        if let Some(last) = &mut self.0
            && let Some((expanded, open)) =
                last.advance(options, prefix, live.reborrow(), &inputs, wrappers)?
        {
            timings.reuse("callback-expansion", 1, usize::from(open));
            return Ok(expanded);
        }
        timings.reuse("callback-expansion", 0, 1);
        let (next, outcome) = Expansion::whole(options, prefix, live, inputs, wrappers)?;
        wrappers.clone_from(&next.to_wrappers);
        if outcome.is_complete(&next) {
            self.0 = Some(next);
        }
        Ok(Expanded::Resolved(outcome))
    }
}

impl Expansion {
    /// Debug builds repeat every expansion that they reuse.
    fn verify(
        &self,
        options: &Options,
        prefix: &proverb_sysroot::Prefix,
        inputs: &Inputs,
        wrappers: &[FileWrappers],
    ) -> Result<()> {
        if !options.verify_incremental && !cfg!(debug_assertions) {
            return Ok(());
        }
        let (trace, mut wrappers) = (&mut Trace::default(), wrappers.to_vec());
        let inputs = inputs.clone();
        let fresh = expand_callbacks(options, Some(prefix), inputs, &mut wrappers, trace)?;
        // An error elsewhere stops a fresh expansion. It is reported later.
        let Expanded::Ready(fresh) = fresh else {
            return Err(Failure::mismatch("callback expansion"));
        };
        if requires_expansion(&fresh.files) {
            return Ok(());
        }
        let same = wrappers == *self.to_wrappers
            && (fresh.files.iter().zip(&*self.to.files).enumerate()).all(|(slot, (a, b))| {
                let (texts, parsed) = ((&a.text, &b.text), (&a.parsed, &b.parsed));
                let source = |trace: &Trace| {
                    let places = trace.places.get(slot).and_then(Option::as_ref);
                    places.map(|places| places.last().map_or(0, |&(_, end)| end))
                };
                match (source(trace), source(&self.trace)) {
                    (None, _) => texts.0 == texts.1 && same_parse(parsed.0, parsed.1),
                    (Some(a), Some(b)) => {
                        a == b
                            && parsed.0.ordinals == parsed.1.ordinals
                            && outline(parsed.0, texts.0, a) == outline(parsed.1, texts.1, b)
                    }
                    (Some(_), None) => false,
                }
            });
        same.then_some(())
            .ok_or_else(|| Failure::mismatch("callback expansion"))
    }
}

/// The text and the declarations of an expanded file up to `end`, and then
/// its generated items in the order of their texts. An expansion that
/// follows an edit adds these in another order. Each node is shown at the
/// same place of the source, and so is each invented name.
fn outline<'a>(parsed: &Parsed, text: &'a SourceText, end: u32) -> impl PartialEq + 'a {
    let map = text.map();
    let declaration = |item: Node<'_>| {
        let span = item.span();
        let shown = |span: Span| map.map(|m| m.shown(span)).map(|s| (s.start, s.end));
        let nodes = item.subtree().map(|n| {
            let (at, len) = (n.span().start - span.start, n.subtree().size_hint().0);
            let end = n.span().end - span.start;
            (n.kind() as u16, at, end, len, shown(n.span()))
        });
        let names = map.map_or(&[][..], |m| m.names_in(span)).iter();
        let names = names.map(|n| (n.at.start - span.start, n.from.start, n.from.end));
        let text = &text[span.start as usize..span.end as usize];
        (text, nodes.collect::<Vec<_>>(), names.collect::<Vec<_>>())
    };
    let items = parsed.tree.root().children();
    let (source, generated): (Vec<_>, Vec<_>) = items.partition(|n| n.span().start < end);
    let source = source.into_iter().map(declaration).collect::<Vec<_>>();
    let mut generated = generated.into_iter().map(declaration).collect::<Vec<_>>();
    generated.sort_unstable();
    (&text[0..end as usize], source, generated)
}

fn requires_expansion(files: &[Arc<FileInput>]) -> bool {
    files.iter().any(|file| file.parsed.tree.has_callbacks())
}

/// Expand for a build that keeps nothing for the next one.
pub(super) fn expand_once(
    options: &Options,
    prefix: Option<&proverb_sysroot::Prefix>,
    inputs: Inputs,
    wrappers: &mut Arc<Vec<FileWrappers>>,
) -> Result<Expanded> {
    let Some(prefix) = prefix else {
        let wrappers = Arc::make_mut(wrappers).as_mut_slice();
        return expand_callbacks(options, None, inputs, wrappers, &mut Trace::default());
    };
    if !requires_expansion(&inputs.files) {
        return Ok(Expanded::Ready(inputs));
    }
    let live = Live {
        resolution: &mut ResolutionSession::default(),
        bodies: &mut ResidentBodies::default(),
        cache: None,
        target: options.target,
        threads: options.threads,
    };
    let (next, outcome) = Expansion::whole(options, prefix, live, inputs, wrappers)?;
    wrappers.clone_from(&next.to_wrappers);
    // The rounds numbered the declarations as they came. The numbers of such
    // a build are those that its expanded sources have on their own.
    Ok(if outcome.is_complete(&next) {
        Expanded::Ready(next.to)
    } else {
        Expanded::Resolved(outcome)
    })
}

/// Lower callback literals of packages with manifests to ordinary items,
/// after adding the library that `--std` names where there is no `prefix`.
/// This keeps nothing between its rounds. It serves where there is no
/// prebuilt library, and to check an expansion that does.
pub(super) fn expand_callbacks(
    options: &Options,
    prefix: Option<&proverb_sysroot::Prefix>,
    mut inputs: Inputs,
    wrappers: &mut [FileWrappers],
    trace: &mut Trace,
) -> Result<Expanded> {
    let clients = inputs.files.len();
    if prefix.is_none() {
        super::add_manifest_std(options, &mut inputs)?;
    }
    // Infer contextual callback signatures from ordinary calls. This pass
    // never admits code. Resolve and check the expanded package as usual.
    // An earlier callback may determine the input of a later one through
    // an associated output. Bindings and closure-typed parameters acquire
    // their call signatures before the literals become concrete records.
    let first = inputs.files.len() - clients;
    while requires_expansion(&inputs.files[first..]) {
        let std = prefix.map(|p| &p.resolved);
        let mut provisional = inputs.clone().resolve(std, options.threads);
        if provisional.errors() != 0 {
            break;
        }
        let start = provisional.world.files.len() - clients;
        let files = start as u32..provisional.world.files.len() as u32;
        let files: Vec<_> = files.map(FileId).collect();
        let checked = proverb_types::check_selected(
            prefix.map(|p| &p.types),
            &provisional,
            options.threads,
            options.target,
            &|sigs| {
                let scope = callbacks::Scope {
                    files: &files,
                    functions: &callbacks::functions(sigs, start),
                    left: &[],
                    written: None,
                    threads: options.threads,
                };
                callbacks::readers(&provisional, scope, sigs)
            },
        );
        let scope = callbacks::Scope {
            files: &files,
            functions: &callbacks::functions(&checked.sigs, start),
            left: &[],
            written: None,
            threads: options.threads,
        };
        let files = &mut Arc::make_mut(&mut inputs.files).as_mut_slice()[first..];
        match round(&provisional, &checked, scope, files, wrappers, trace) {
            Ok(true) => {}
            Ok(false) => break,
            Err(reports) => {
                for (file, d) in reports {
                    provisional.files[file.0 as usize].diags.push(d);
                }
                return Ok(Expanded::Rejected(Box::new(provisional)));
            }
        }
    }
    Ok(Expanded::Ready(inputs))
}

/// Rewrite the callbacks of the package's files whose signatures are known
/// by now, and report whether there was any. If one is invalid, nothing is
/// rewritten, and the diagnostics say why.
fn round(
    resolved: &Resolved,
    checked: &proverb_types::Selected,
    scope: callbacks::Scope<'_>,
    files: &mut [Arc<FileInput>],
    wrappers: &mut [FileWrappers],
    trace: &mut Trace,
) -> std::result::Result<bool, Vec<(FileId, Diagnostic)>> {
    let round = callbacks::Round {
        scope,
        resolved,
        checked,
        names: &callbacks::Names::new(resolved, scope, &checked.sigs),
    };
    let first = resolved.world.files.len() - files.len();
    let (reports, immediate) = callbacks::diagnostics::validate(round, first);
    if !reports.is_empty() {
        return Err(reports);
    }
    Ok(callbacks::lower(round, files, wrappers, immediate, trace))
}
