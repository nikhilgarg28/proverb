//! Expand callback literals before a target is resolved. A session keeps the
//! last expansion and follows edits that cannot change it.
use super::{Options, Timings, callbacks};
use crate::pipeline::{Failure, Result};
use crate::testing::FileWrappers;
use proverb_resolve::Inputs;
use proverb_resolve::organization::FileInput;
use proverb_syntax::{Kind, Node, Parsed, SourceText, Span};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

mod splice;

pub(super) enum Expanded {
    /// No callback literal is left to expand. The inputs are not resolved.
    Ready(Inputs),
    /// A callback is invalid. The diagnostics are in this resolution.
    Rejected(Box<proverb_resolve::Resolved>),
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
type Places = Arc<Vec<(u32, u32)>>;

/// What an edit is compared with, to tell that it leaves an expansion alone.
#[derive(Clone, Default)]
pub(super) struct Trace {
    /// Those of each file that was rewritten.
    places: Vec<Option<Places>>,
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
        }
        self.places.iter_mut().map(FileTrace)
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
        Some(item.subtree().all(|n| match n.kind() {
            Kind::ClosureExpr | Kind::ClosureType => false,
            Kind::Ident => {
                let name = n.span().start - span.start..n.span().end - span.start;
                !self.shares(&source[name.start as usize..name.end as usize])
            }
            _ => true,
        }))
    }
}

/// The record of one file.
pub(super) struct FileTrace<'a>(&'a mut Option<Places>);

impl FileTrace<'_> {
    /// Record the file's declarations before its first rewriting.
    pub(super) fn begin(&mut self, tree: &proverb_syntax::Tree, len: usize) {
        self.0.get_or_insert_with(|| {
            let items = tree.root().children().flat_map(splice::declarations);
            let starts = items.map(|n| n.span().start).chain([len as u32]);
            Arc::new(starts.map(|at| (at, at)).collect())
        });
    }

    pub(super) fn moved(&mut self, translate: &dyn Fn(u32) -> u32) {
        for (_, at) in self.0.iter_mut().flat_map(Arc::make_mut) {
            *at = translate(*at);
        }
    }
}

/// A file whose declarations changed.
struct Edited<'a> {
    slot: usize,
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
}

impl<'a> From<&'a Arc<FileInput>> for splice::File<'a> {
    fn from(file: &'a Arc<FileInput>) -> Self {
        let (parsed, text) = (&file.parsed, &file.text);
        Self { parsed, text }
    }
}

impl Expansion {
    /// Follow edits to the inputs. A function that writes a callback comes
    /// back as it is in the source, for another expansion of the result.
    fn follow(&self, inputs: &Inputs, wrappers: &[FileWrappers]) -> Option<Step> {
        if !self.from.same_places(inputs) || self.from_wrappers.len() != wrappers.len() {
            return None;
        }
        let mut step = Step::default();
        let mut changed = Vec::new();
        for (slot, (old, new)) in self.from.files.iter().zip(&*inputs.files).enumerate() {
            if Arc::ptr_eq(old, new) || old.text == new.text && same_parse(&old.parsed, &new.parsed)
            {
                if self.from_wrappers.get(slot) != wrappers.get(slot) {
                    return None;
                }
                continue;
            }
            let to = splice::File::from(&self.to.files[slot]);
            let (old, new) = (splice::File::from(old), splice::File::from(new));
            if let Some(file) = self.edit(slot, old, new, to.text) {
                step.files.push((slot, file));
                continue;
            }
            changed.push(Edited {
                slot,
                old,
                new,
                to,
                changes: splice::Changes::between(&self.trace, old, new)?,
            });
        }
        if !changed.is_empty() && !self.unread(inputs, &changed)? {
            return None;
        }
        for file in &changed {
            let wrappers = wrappers.get(file.slot).map_or(&[][..], |file| file);
            let places = self.trace.places.get(file.slot).and_then(Option::as_ref);
            let rewritten = match places {
                Some(places) => Some(splice::splice(file, places, wrappers)?),
                None => None,
            };
            step.files.push((file.slot, rewritten));
            step.declared.push(file.slot);
        }
        Some(step)
    }

    /// Whether a function that writes a callback is back.
    fn is_open(&self, inputs: &Inputs, step: &Step) -> bool {
        step.files.iter().any(|(slot, file)| match file {
            Some(file) => file.parsed.tree.has_callbacks(),
            None => inputs.files[*slot].parsed.tree.has_callbacks(),
        })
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
                to[*slot] = match file {
                    Some(file) => file.wrappers.clone(),
                    None => wrappers[*slot].clone(),
                };
            }
        }
        for (slot, file) in step.files {
            let Some(file) = file else { continue };
            let row = Arc::make_mut(&mut to[slot]);
            (row.parsed, row.text) = (file.parsed, file.text);
            self.trace.places[slot] = Some(file.places);
        }
        (self.from, self.from_wrappers) = (inputs.clone(), wrappers.clone());
    }

    /// Whether no function that expansion reads names anything that changed.
    fn unread(&self, inputs: &Inputs, changed: &[Edited<'_>]) -> Option<bool> {
        let mut names: HashSet<&str> = (changed.iter())
            .flat_map(|file| file.changes.names.iter().copied())
            .collect();
        let mut left: Vec<&str> = names.iter().copied().collect();
        let part = |c: char| c.is_alphanumeric() || c == '_';
        while let Some(name) = left.pop() {
            for (slot, file) in inputs.files.iter().enumerate() {
                let (source, tree) = (&file.text, &file.parsed.tree);
                let text: &str = source;
                let written = changed.iter().find(|file| file.slot == slot);
                for (at, _) in text.match_indices(name) {
                    let (before, after) = (&text[..at], &text[at + name.len()..]);
                    if before.ends_with(part) || after.starts_with(part) {
                        continue;
                    }
                    let at = at as u32;
                    let around = |n: &Node<'_>| n.span().start <= at && at < n.span().end;
                    let item = match tree.function_at(at) {
                        Some((item, _)) => item,
                        // A comment, or a declaration of another target,
                        // is not in the tree.
                        None => match tree.root().children().find(around) {
                            Some(item) => item,
                            None => continue,
                        },
                    };
                    // An import can give it another name.
                    if item.kind() == Kind::UseItem {
                        let given = splice::imported(file.into(), item);
                        left.extend(given.filter(|name| names.insert(name)));
                        continue;
                    }
                    let start = item.span().start;
                    if !written.is_some_and(|file| file.changes.written.contains(&start))
                        && !self.trace.ignores_item(item, source)?
                    {
                        return Some(false);
                    }
                }
            }
        }
        Some(true)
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
    /// Expand beside the shipped library, or follow the last expansion.
    pub(super) fn expand(
        &mut self,
        options: &Options,
        prefix: &proverb_sysroot::Prefix,
        inputs: Inputs,
        wrappers: &mut Arc<Vec<FileWrappers>>,
        timings: &mut Timings,
    ) -> Result<Expanded> {
        if !requires_expansion(&inputs.files) {
            self.0 = None;
            return Ok(Expanded::Ready(inputs));
        }
        if let Some(last) = &mut self.0
            && let Some(step) = last.follow(&inputs, wrappers)
        {
            // Only the functions that changed have callbacks left. The rest
            // is as a whole expansion of the new inputs would leave it.
            let open = last.is_open(&inputs, &step);
            timings.reuse("callback-expansion", 1, usize::from(open));
            if open {
                let mut next = last.clone();
                next.take(step, &inputs, wrappers);
                let expanded = expand_callbacks(
                    options,
                    Some(prefix),
                    next.to.clone(),
                    Arc::make_mut(&mut next.to_wrappers).as_mut_slice(),
                    &mut next.trace,
                )?;
                match expanded {
                    Expanded::Ready(to) if !requires_expansion(&to.files) => next.to = to,
                    // The callback is not valid yet. A later edit of it
                    // follows the last expansion that was complete.
                    expanded => {
                        *wrappers = next.to_wrappers;
                        return Ok(expanded);
                    }
                }
                *last = next;
            } else {
                last.take(step, &inputs, wrappers);
            }
            // Debug builds repeat every expansion that they reuse.
            if options.verify_incremental || cfg!(debug_assertions) {
                last.verify(options, prefix, inputs, wrappers.to_vec())?;
            }
            wrappers.clone_from(&last.to_wrappers);
            return Ok(Expanded::Ready(last.to.clone()));
        }
        timings.reuse("callback-expansion", 0, 1);
        let (from, from_wrappers) = (inputs.clone(), wrappers.clone());
        let mut trace = Trace::default();
        let bridges = Arc::make_mut(wrappers).as_mut_slice();
        let expanded = expand_callbacks(options, Some(prefix), inputs, bridges, &mut trace)?;
        if let Expanded::Ready(to) = &expanded
            && !requires_expansion(&to.files)
        {
            for file in &*from.files {
                trace.alias(file);
            }
            self.0 = Some(Expansion {
                from,
                from_wrappers,
                to: to.clone(),
                to_wrappers: wrappers.clone(),
                trace,
            });
        }
        Ok(expanded)
    }
}

impl Expansion {
    fn verify(
        &self,
        options: &Options,
        prefix: &proverb_sysroot::Prefix,
        inputs: Inputs,
        mut wrappers: Vec<FileWrappers>,
    ) -> Result<()> {
        let trace = &mut Trace::default();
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

/// Lower callback literals of packages with manifests to ordinary items,
/// after adding the library that `--std` names where there is no `prefix`.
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
        let checked = proverb_types::check_selected(
            prefix.map(|p| &p.types),
            &provisional,
            options.threads,
            options.target,
            &|sigs| callbacks::readers(&provisional, sigs, start),
        );
        let names = callbacks::Names::new(&provisional, &checked.sigs, start, options.threads);
        let immediate = callbacks::diagnostics::validate(
            &mut provisional,
            &checked,
            &names,
            start,
            options.threads,
        );
        if provisional.errors() != 0 {
            return Ok(Expanded::Rejected(Box::new(provisional)));
        }
        let round = callbacks::Round {
            resolved: &provisional,
            checked: &checked,
            names: &names,
            threads: options.threads,
        };
        let files = Arc::make_mut(&mut inputs.files).as_mut_slice();
        if !callbacks::lower(round, &mut files[first..], wrappers, immediate, trace) {
            break;
        }
    }
    Ok(Expanded::Ready(inputs))
}
