//! Expand callback literals before a target is resolved. A session keeps the
//! last expansion and follows edits that cannot change it.
use super::{Options, ResolverInputs, Timings, callbacks};
use crate::pipeline::{Failure, Result};
use crate::testing::ReportWrapper;
use proverb_syntax::{Kind, Parsed, SourceText};
use std::collections::HashSet;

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

struct Expansion {
    from: ResolverInputs,
    from_wrappers: Vec<Vec<ReportWrapper>>,
    to: ResolverInputs,
    to_wrappers: Vec<Vec<ReportWrapper>>,
    trace: Trace,
}

/// What an edit is compared with, to tell that it leaves an expansion alone.
#[derive(Default)]
pub(super) struct Trace {
    /// For each file that was rewritten, where each of its functions started
    /// and where it starts now.
    functions: Vec<Option<Vec<(u32, u32)>>>,
    /// The names of functions whose callers are rewritten with them, or
    /// whose bodies are copied, and every import alias.
    names: HashSet<String>,
}

impl Trace {
    pub(super) fn name(&mut self, name: &str) {
        if !self.names.contains(name) {
            self.names.insert(name.to_owned());
        }
    }

    /// An alias is another way to write any of the names.
    fn name_aliases(&mut self, inputs: &ResolverInputs) {
        let files = inputs.sources.iter().flat_map(|s| &s.files);
        for ((_, text), parsed) in files.zip(&inputs.parsed) {
            let renames = |n: &proverb_syntax::Node<'_>| {
                n.kind() == Kind::UseTree && n.child(Kind::As).is_some()
            };
            for tree in parsed.tree.all().filter(renames) {
                for name in tree.children().filter(|n| n.kind() == Kind::Ident) {
                    self.name(name.text(text));
                }
            }
        }
    }

    /// Record a file's functions before its first rewriting.
    pub(super) fn begin(&mut self, slot: usize, tree: &proverb_syntax::Tree) {
        if self.functions.len() <= slot {
            self.functions.resize(slot + 1, None);
        }
        self.functions[slot]
            .get_or_insert_with(|| tree.function_starts().map(|at| (at, at)).collect());
    }

    pub(super) fn moved(&mut self, slot: usize, translate: &dyn Fn(u32) -> u32) {
        for (_, at) in self.functions[slot].iter_mut().flatten() {
            *at = translate(*at);
        }
    }

    /// Whether the function at `at` neither writes a callback nor names
    /// anything that expansion treats together with its callers. Nothing in
    /// its body is then read or changed by the expansion.
    fn ignores(&self, parsed: &Parsed, text: &SourceText, at: u32) -> Option<bool> {
        let (item, _) = parsed.tree.function_at(at)?;
        let span = item.span();
        let source = text.slice(span.start as usize..span.end as usize)?;
        // Generated names avoid those written anywhere in the file.
        if source.contains("Proverb") {
            return Some(false);
        }
        let mut nodes = (item.index()..item.end_index()).map(|i| parsed.tree.node(i));
        Some(nodes.all(|n| match n.kind() {
            Kind::ClosureExpr | Kind::ClosureType => false,
            Kind::Ident => {
                let name = n.span().start - span.start..n.span().end - span.start;
                !(self.names).contains(&source[name.start as usize..name.end as usize])
            }
            _ => true,
        }))
    }
}

impl Expansion {
    /// Follow edits that each stay inside the body of one function that the
    /// expansion ignores, before and after the edit. Every signature is as
    /// it was, so each other function expands as before.
    fn advance(&mut self, inputs: &ResolverInputs, wrappers: &[Vec<ReportWrapper>]) -> Option<()> {
        if !self.from.same_packages(inputs) {
            return None;
        }
        let mut old_files = self.from.sources.iter_mut().flat_map(|s| &mut s.files);
        let mut new_files = inputs.sources.iter().flat_map(|s| &s.files);
        let mut to_files = self.to.sources.iter_mut().flat_map(|s| &mut s.files);
        for (i, new) in inputs.parsed.iter().enumerate() {
            let old = &mut self.from.parsed[i];
            let to = &mut self.to.parsed[i];
            let (_, old_text) = old_files.next()?;
            let (_, new_text) = new_files.next()?;
            let (_, to_text) = to_files.next()?;
            if old_text == new_text && same_parse(old, new) {
                continue;
            }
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
            let functions = self.trace.functions.get_mut(i).and_then(Option::as_mut);
            let Some(functions) = functions else {
                *to = new.clone();
                *to_text = new_text.clone();
                if let Some((to, new)) = self.to_wrappers.get_mut(i).zip(wrappers.get(i)) {
                    to.clone_from(new);
                }
                (*old, *old_text) = (new.clone(), new_text.clone());
                continue;
            };
            let next = functions.partition_point(|&(start, _)| start <= at);
            let (start, now) = *functions.get(next.checked_sub(1)?)?;
            let by = i64::from(now) - i64::from(start);
            let grown = i64::try_from(new_text.len()).ok()? - i64::try_from(old_text.len()).ok()?;
            let end = usize::try_from(i64::try_from(edit.end).ok()? + grown).ok()?;
            let place = |at: usize| usize::try_from(i64::try_from(at).ok()? + by).ok();
            let text = to_text.splice(
                &to.tree,
                place(edit.start)?..place(edit.end)?,
                new_text.slice(edit.start..end)?,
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
                for wrapper in self.to_wrappers.get_mut(i).into_iter().flatten() {
                    wrapper.project(token, body);
                }
                if let Some(ordinals) = &mut to.ordinals {
                    for (start, _) in std::sync::Arc::make_mut(ordinals) {
                        *start = token.span(proverb_syntax::Span::new(*start, *start)).start;
                    }
                }
                to.tree = tree;
                for (from, to) in &mut functions[next..] {
                    *from = u32::try_from(i64::from(*from) + grown).ok()?;
                    *to = u32::try_from(i64::from(*to) + grown).ok()?;
                }
            }
            *to_text = text;
            (*old, *old_text) = (new.clone(), new_text.clone());
        }
        self.to.organization.clone_from(&inputs.organization);
        self.from.organization.clone_from(&inputs.organization);
        self.from_wrappers = wrappers.to_vec();
        Some(())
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
        let last = self.0.take().and_then(|mut last| {
            let same = last.from_wrappers == *wrappers && last.from.same(&inputs);
            (same || last.advance(&inputs, wrappers).is_some()).then_some(last)
        });
        timings.reuse(
            "callback-expansion",
            usize::from(last.is_some()),
            usize::from(last.is_none()),
        );
        if let Some(last) = last {
            // Debug builds repeat every expansion that they reuse.
            if options.verify_incremental || cfg!(debug_assertions) {
                last.verify(options, prefix, inputs, wrappers.clone())?;
            }
            wrappers.clone_from(&last.to_wrappers);
            let inputs = last.to.clone();
            self.0 = Some(last);
            return Ok(Expanded::Ready(inputs));
        }
        let (from, from_wrappers) = (inputs.clone(), wrappers.clone());
        let mut trace = Trace::default();
        let expanded = expand_callbacks(options, Some(prefix), inputs, wrappers, &mut trace)?;
        if let Expanded::Ready(to) = &expanded
            && !requires_expansion(&to.parsed)
        {
            trace.name_aliases(&from);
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
        let files = |inputs: &ResolverInputs| {
            let files = inputs.sources.iter().flat_map(|s| s.files.clone());
            files.collect::<Vec<_>>()
        };
        let same = wrappers == self.to_wrappers
            && files(&fresh) == files(&self.to)
            && (fresh.parsed.iter().zip(&self.to.parsed)).all(|(a, b)| same_parse(a, b));
        same.then_some(())
            .ok_or_else(|| Failure::mismatch("callback expansion"))
    }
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
        let names = callbacks::Names::new(&checked.sigs, start);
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
