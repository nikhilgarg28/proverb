//! Expand callback literals before a target is resolved. A session keeps the
//! last expansion and follows edits that cannot change it.
use super::{Options, ResolverInputs, Timings, callbacks};
use crate::pipeline::{Failure, Result};
use crate::testing::ReportWrapper;
use proverb_syntax::{Kind, Node, Parsed, SourceText, Span};
use std::collections::{HashMap, HashSet};

mod splice;

pub(super) enum Expanded {
    /// No callback literal is left to expand. The inputs are not resolved.
    Ready(ResolverInputs),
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
    from: ResolverInputs,
    from_wrappers: Vec<Vec<ReportWrapper>>,
    to: ResolverInputs,
    to_wrappers: Vec<Vec<ReportWrapper>>,
    trace: Trace,
}

/// What an edit is compared with, to tell that it leaves an expansion alone.
#[derive(Clone, Default)]
pub(super) struct Trace {
    /// For each file that was rewritten, where each of its declarations
    /// started and where it starts now, and last where its source ended.
    /// The generated items follow.
    places: Vec<Option<Vec<(u32, u32)>>>,
    /// The names of functions whose callers are rewritten with them, or
    /// whose bodies are copied.
    names: HashSet<String>,
    /// What each import alias can stand for, by the names in its path.
    aliases: HashMap<String, HashSet<String>>,
}

impl Trace {
    pub(super) fn name(&mut self, name: &str) {
        if !self.names.contains(name) {
            self.names.insert(name.to_owned());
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
    fn alias(&mut self, parsed: &Parsed, text: &SourceText) {
        let uses = parsed.tree.root().children();
        let uses = uses.filter(|n| n.kind() == Kind::UseItem);
        let renames = |n: &Node<'_>| n.kind() == Kind::UseTree && n.child(Kind::As).is_some();
        for tree in uses.flat_map(Node::subtree).filter(renames) {
            let names = tree.children().filter(|n| n.kind() == Kind::Ident);
            let mut names = names.map(|n| n.text(text).to_owned()).collect::<Vec<_>>();
            if let Some(alias) = names.pop() {
                self.aliases.entry(alias).or_default().extend(names);
            }
        }
    }

    /// Record a file's declarations before its first rewriting.
    pub(super) fn begin(&mut self, slot: usize, tree: &proverb_syntax::Tree, len: usize) {
        if self.places.len() <= slot {
            self.places.resize(slot + 1, None);
        }
        self.places[slot].get_or_insert_with(|| {
            let items = tree.root().children().flat_map(splice::declarations);
            let starts = items.map(|n| n.span().start).chain([len as u32]);
            starts.map(|at| (at, at)).collect()
        });
    }

    pub(super) fn moved(&mut self, slot: usize, translate: &dyn Fn(u32) -> u32) {
        for (_, at) in self.places[slot].iter_mut().flatten() {
            *at = translate(*at);
        }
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

/// A file whose declarations changed.
struct Edited<'a> {
    slot: usize,
    old: splice::File<'a>,
    new: splice::File<'a>,
    /// The old file expanded.
    to: splice::File<'a>,
    changes: splice::Changes<'a>,
}

/// One file of the next expansion.
struct Update {
    slot: usize,
    parsed: Parsed,
    text: SourceText,
    wrappers: Vec<ReportWrapper>,
    places: Option<Vec<(u32, u32)>>,
}

impl ResolverInputs {
    fn texts(&self) -> impl Iterator<Item = &SourceText> {
        let files = self.sources.iter().flat_map(|s| &s.files);
        files.map(|(_, text)| text)
    }
}

impl Expansion {
    /// Follow edits to the inputs. A function that writes a callback comes
    /// back as it is in the source, for another expansion of the result.
    fn advance(&self, inputs: &ResolverInputs, wrappers: &[Vec<ReportWrapper>]) -> Option<Self> {
        if !self.from.same_packages(inputs) {
            return None;
        }
        let mut updates = Vec::new();
        let mut changed = Vec::new();
        let texts = self.from.texts().zip(inputs.texts()).zip(self.to.texts());
        for (slot, ((old_text, new_text), to_text)) in texts.enumerate() {
            let (old, new) = (&self.from.parsed[slot], &inputs.parsed[slot]);
            if old_text == new_text && same_parse(old, new) {
                continue;
            }
            let file = |parsed, text| splice::File { parsed, text };
            let to = file(&self.to.parsed[slot], to_text);
            let (old, new) = (file(old, old_text), file(new, new_text));
            if let Some(update) = self.edit(slot, old, new, to.text, wrappers) {
                updates.push(update);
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
        if !self.unread(inputs, &changed)? {
            return None;
        }
        for file in &changed {
            let (slot, new) = (file.slot, file.new);
            let wrappers = wrappers.get(slot).map_or(&[][..], Vec::as_slice);
            let places = self.trace.places.get(slot).and_then(Option::as_ref);
            updates.push(match places {
                Some(places) => splice::splice(file, places, wrappers)?,
                None => Update {
                    slot,
                    parsed: new.parsed.clone(),
                    text: new.text.clone(),
                    wrappers: wrappers.to_vec(),
                    places: None,
                },
            });
        }
        let mut next = self.clone();
        for file in &changed {
            next.trace.alias(file.new.parsed, file.new.text);
        }
        (next.from, next.from_wrappers) = (inputs.clone(), wrappers.to_vec());
        next.to.organization.clone_from(&inputs.organization);
        updates.sort_unstable_by_key(|u| u.slot);
        let mut updates = updates.into_iter().peekable();
        let ResolverInputs {
            sources, parsed, ..
        } = &mut next.to;
        let texts = sources.iter_mut().flat_map(|s| &mut s.files);
        for (slot, (_, text)) in texts.enumerate() {
            let Some(update) = updates.next_if(|u| u.slot == slot) else {
                continue;
            };
            (parsed[slot], *text) = (update.parsed, update.text);
            if let Some(wrappers) = next.to_wrappers.get_mut(slot) {
                *wrappers = update.wrappers;
            }
            if let Some(places) = next.trace.places.get_mut(slot) {
                *places = update.places;
            }
        }
        Some(next)
    }

    /// Whether no function that expansion reads names anything that changed.
    fn unread(&self, inputs: &ResolverInputs, changed: &[Edited<'_>]) -> Option<bool> {
        let names: HashSet<&str> = (changed.iter())
            .flat_map(|file| file.changes.names.iter().copied())
            .collect();
        let part = |c: char| c.is_alphanumeric() || c == '_';
        for (slot, source) in inputs.texts().enumerate() {
            let text: &str = source;
            let tree = &inputs.parsed[slot].tree;
            let written = changed.iter().find(|file| file.slot == slot);
            for name in &names {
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
        wrappers: &[Vec<ReportWrapper>],
    ) -> Option<Update> {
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
            return Some(Update {
                slot,
                parsed: new.clone(),
                text: new_text.clone(),
                wrappers: wrappers.get(slot).cloned().unwrap_or_default(),
                places: None,
            });
        };
        let mut to = self.to.parsed[slot].clone();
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
            for wrapper in &mut wrappers {
                wrapper.project(token, body);
            }
            if let Some(ordinals) = &mut to.ordinals {
                for (start, _) in std::sync::Arc::make_mut(ordinals) {
                    *start = token.span(proverb_syntax::Span::new(*start, *start)).start;
                }
            }
            to.tree = tree;
            for (from, to) in &mut places[next..] {
                *from = u32::try_from(i64::from(*from) + grown).ok()?;
                *to = u32::try_from(i64::from(*to) + grown).ok()?;
            }
        }
        Some(Update {
            slot,
            parsed: to,
            text,
            wrappers,
            places: Some(places),
        })
    }
}

fn same_parse(a: &Parsed, b: &Parsed) -> bool {
    a.tree.same_layout(&b.tree)
        && a.ordinals == b.ordinals
        && a.diags.is_empty()
        && b.diags.is_empty()
}

impl ResolverInputs {
    /// Whether the packages have the same files, modules and edges. Where a
    /// module is declared may have moved.
    fn same_packages(&self, other: &Self) -> bool {
        use proverb_resolve::package::Layout;
        self.sources.len() == other.sources.len()
            && self.parsed.len() == other.parsed.len()
            && self.edges == other.edges
            && self.organization.len() == other.organization.len()
            && (self.organization.iter().zip(&other.organization)).all(|(a, b)| match (a, b) {
                (Some(a), Some(b)) => a.same_place(b),
                (a, b) => a.is_none() && b.is_none(),
            })
            && self.sources.iter().zip(&other.sources).all(|(a, b)| {
                matches!((&a.layout, &b.layout), (Layout::Root, Layout::Root))
                    && a.name == b.name
                    && a.standard == b.standard
                    && a.shown_under == b.shown_under
                    && a.files.len() == b.files.len()
                    && (a.files.iter().zip(&b.files)).all(|((a, _), (b, _))| a == b)
            })
    }

    /// Whether every file, module and edge is the one `other` has. An
    /// unedited file normally shares its text and tree with the last request.
    fn same(&self, other: &Self) -> bool {
        let texts = |inputs: &Self| {
            let files = inputs.sources.iter().flat_map(|s| &s.files);
            files.map(|(_, text)| text.clone()).collect::<Vec<_>>()
        };
        self.same_packages(other)
            && self.organization == other.organization
            && texts(self) == texts(other)
            && (self.parsed.iter().zip(&other.parsed)).all(|(a, b)| same_parse(a, b))
    }
}

impl ExpansionSession {
    /// Expand beside the shipped library, or follow the last expansion.
    pub(super) fn expand(
        &mut self,
        options: &Options,
        prefix: &proverb_sysroot::Prefix,
        inputs: ResolverInputs,
        wrappers: &mut Vec<Vec<ReportWrapper>>,
        timings: &mut Timings,
    ) -> Result<Expanded> {
        if !requires_expansion(&inputs.parsed) {
            self.0 = None;
            return Ok(Expanded::Ready(inputs));
        }
        let last = self.0.as_ref().and_then(|last| {
            if last.from_wrappers == *wrappers && last.from.same(&inputs) {
                return Some(last.clone());
            }
            last.advance(&inputs, wrappers)
        });
        if let Some(mut last) = last {
            // Only the functions that changed have callbacks left. The rest
            // is as a whole expansion of the new inputs would leave it.
            let whole = !requires_expansion(&last.to.parsed);
            timings.reuse("callback-expansion", 1, usize::from(!whole));
            if !whole {
                let expanded = expand_callbacks(
                    options,
                    Some(prefix),
                    last.to,
                    &mut last.to_wrappers,
                    &mut last.trace,
                )?;
                match expanded {
                    Expanded::Ready(to) if !requires_expansion(&to.parsed) => last.to = to,
                    // The callback is not valid yet. A later edit of it
                    // follows the last expansion that was complete.
                    expanded => {
                        *wrappers = last.to_wrappers;
                        return Ok(expanded);
                    }
                }
            }
            // Debug builds repeat every expansion that they reuse.
            if options.verify_incremental || cfg!(debug_assertions) {
                last.verify(options, prefix, inputs, wrappers.clone())?;
            }
            wrappers.clone_from(&last.to_wrappers);
            let inputs = last.to.clone();
            self.0 = Some(last);
            return Ok(Expanded::Ready(inputs));
        }
        timings.reuse("callback-expansion", 0, 1);
        let (from, from_wrappers) = (inputs.clone(), wrappers.clone());
        let mut trace = Trace::default();
        let expanded = expand_callbacks(options, Some(prefix), inputs, wrappers, &mut trace)?;
        if let Expanded::Ready(to) = &expanded
            && !requires_expansion(&to.parsed)
        {
            for (parsed, text) in from.parsed.iter().zip(from.texts()) {
                trace.alias(parsed, text);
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
        inputs: ResolverInputs,
        mut wrappers: Vec<Vec<ReportWrapper>>,
    ) -> Result<()> {
        let trace = &mut Trace::default();
        let fresh = expand_callbacks(options, Some(prefix), inputs, &mut wrappers, trace)?;
        // An error elsewhere stops a fresh expansion. It is reported later.
        let Expanded::Ready(fresh) = fresh else {
            return Err(Failure::mismatch("callback expansion"));
        };
        if requires_expansion(&fresh.parsed) {
            return Ok(());
        }
        let same = wrappers == self.to_wrappers
            && (fresh.texts().zip(self.to.texts()).enumerate()).all(|(slot, texts)| {
                let parsed = (&fresh.parsed[slot], &self.to.parsed[slot]);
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

fn requires_expansion(parsed: &[proverb_syntax::Parsed]) -> bool {
    parsed.iter().any(|p| p.tree.has_callbacks())
}

/// Lower callback literals of packages with manifests to ordinary items,
/// after adding the library that `--std` names where there is no `prefix`.
pub(super) fn expand_callbacks(
    options: &Options,
    prefix: Option<&proverb_sysroot::Prefix>,
    mut inputs: ResolverInputs,
    wrappers: &mut [Vec<ReportWrapper>],
    trace: &mut Trace,
) -> Result<Expanded> {
    let clients = inputs.parsed.len();
    let packages = inputs.sources.len();
    if prefix.is_none() {
        super::add_manifest_std(
            options,
            &mut inputs.sources,
            &mut inputs.parsed,
            &mut inputs.organization,
        )?;
    }
    // Infer contextual callback signatures from ordinary calls. This pass
    // never admits code. Resolve and check the expanded package as usual.
    // An earlier callback may determine the input of a later one through
    // an associated output. Bindings and closure-typed parameters acquire
    // their call signatures before the literals become concrete records.
    let first = inputs.parsed.len() - clients;
    let first_package = inputs.sources.len() - packages;
    while requires_expansion(&inputs.parsed[first..]) {
        let mut provisional = inputs.clone().resolve(prefix, options.threads);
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
        let names = callbacks::Names::new(&provisional, &checked.sigs, start);
        let immediate = callbacks::diagnostics::validate(&mut provisional, &checked, &names, start);
        if provisional.errors() != 0 {
            return Ok(Expanded::Rejected(Box::new(provisional)));
        }
        let round = callbacks::Round {
            resolved: &provisional,
            checked: &checked,
            names: &names,
        };
        if !callbacks::lower(
            round,
            &mut inputs.sources[first_package..],
            &mut inputs.parsed[first..],
            wrappers,
            immediate,
            trace,
        ) {
            break;
        }
    }
    Ok(Expanded::Ready(inputs))
}
