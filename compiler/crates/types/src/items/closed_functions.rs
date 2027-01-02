//! Reuse the checked body of a closed module function. The only hole is
//! its name. Parameters through the end of the function are copied as a
//! single range of syntax nodes by the resolver. Keep all addresses
//! relative to that range. A miss falls back to the ordinary body job.

use super::{Def, FnSig, ItemId, Reader, Resolved, Sigs, Ty, last_segment};
use crate::check::{Body, FnResult};
use proverb_syntax::{Kind as K, Span, hash::FastMap};
use std::sync::Arc;

#[derive(Default)]
pub(crate) struct Functions {
    bodies: FastMap<String, Closed>,
    // Written functions reached from a quoted module function, even
    // when a macro is never invoked. Regenerated with the signatures.
    pub(crate) helpers: Vec<crate::declaring_calls::Target>,
    // The trait header check pins the defining file and method node.
    // Keep each quote's contribution to the union, even for unused quotes.
    pub(super) roots: FastMap<(super::FileId, u32), Box<[crate::declaring_calls::Target]>>,
    /// Present only when the complete macro index consists of module
    /// templates and can be rebuilt without allocating runtime methods.
    pub(super) modules: Vec<ItemId>,
}

struct Closed {
    ret: Ty,
    params: Vec<Ty>,
    first: u32,
    start: u32,
    body: Body,
    locals: Vec<(Span, String, String)>,
}

fn range<'a>(
    reader: &Reader<'a>,
    f: &FnSig,
    generated: bool,
) -> Option<(std::borrow::Cow<'a, str>, u32, u32)> {
    let file = reader.unrecorded().world.file(f.file);
    let decl = file.parsed.tree.node(f.node);
    if generated && decl.span().start < file.expansion.as_ref()?.written {
        return None;
    }
    if f.owner.is_some() || f.trait_owner.is_some() || f.logic || !f.generics.is_empty() {
        return None;
    }
    let params = decl.child(K::Params)?;
    let start = params.span().start;
    let key = file.text.part(start as usize..decl.span().end as usize)?;
    Some((key, params.index(), start))
}

impl Sigs {
    /// A broken quote is diagnosed in its definition even with no callers.
    /// Keep checking all generated bodies. Only discard a report if every
    /// label and edit maps to the same diagnostic in that very definition.
    /// No successful check or cached body depends on this comparison.
    pub(crate) fn remove_repeated_template_errors(
        &self,
        resolved: &Resolved,
        files: &mut [crate::FileTypes],
    ) {
        let world = &resolved.world;
        for ((file, names), reports) in world.files.iter().zip(&resolved.files).zip(files) {
            let Some(expansion) = &file.expansion else {
                continue;
            };
            if !reports
                .diags
                .iter()
                .any(|d| !d.is_warning() && d.primary.span.start >= expansion.written)
            {
                continue;
            }
            // Resolve the actual invocation, including an imported alias.
            // A similar looking declaration in another macro is unrelated.
            let tree = &file.parsed.tree;
            let sites: FastMap<_, _> = tree
                .root()
                .children()
                .filter_map(|site| {
                    if site.kind() != K::MacroInvocation {
                        return None;
                    }
                    let path = site.child(K::BangExpr)?.child(K::PathExpr)?;
                    let Def::Item(id) = names.uses.def(last_segment(path)?.index())? else {
                        return None;
                    };
                    Some((site.span().start, id))
                })
                .collect();
            let repeated = |d: &proverb_syntax::Diagnostic| -> Option<()> {
                let at = d.primary.span.start;
                let origins = &expansion.origins;
                let origin = origins.get(origins.partition_point(|o| o.generated.end <= at))?;
                if at < origin.generated.start || at >= origin.generated.end {
                    return None;
                }
                let item = world.item(*sites.get(&origin.at.start)?);
                let source = world.file(item.file);
                let definition = source.parsed.tree.node(item.node);
                let (copy, None) = tree.function_at(at)? else {
                    return None;
                };
                if definition.kind() != K::MacroItem || copy.kind() != K::FnItem {
                    return None;
                }
                let start = copy.child(K::Params)?.span().start;
                let end = copy.span().end;
                let text = file.text.part(start as usize..end as usize)?;
                for original in definition.subtree().filter(|n| n.kind() == K::FnItem) {
                    let Some(params) = original.child(K::Params) else {
                        continue;
                    };
                    let base = params.span().start;
                    if original.span().end - base != end - start
                        || source
                            .text
                            .part(base as usize..original.span().end as usize)?
                            != text
                    {
                        continue;
                    }
                    let moved = d.moved(|span| {
                        (start <= span.start && span.end <= end).then(|| {
                            Span::new(base + (span.start - start), base + (span.end - start))
                        })
                    })?;
                    if self.diags.contains(&(item.file, moved)) {
                        return Some(());
                    }
                }
                None
            };
            reports.diags.retain(|d| {
                d.is_warning() || d.primary.span.start < expansion.written || repeated(d).is_none()
            });
        }
    }
}

impl Functions {
    pub(super) fn record(&mut self, reader: &Reader<'_>, f: &FnSig, result: FnResult) {
        let Some(body) = result.body else { return };
        // Be exhaustive. Extending Body requires deciding how each new
        // field is copied or whether it must disable sharing.
        let Body {
            source_projections,
            handles,
            let_hidden,
            constructions,
            local: _,
            exprs: _,
            locals: _,
            pats,
            calls,
            chains,
            implementations,
            call_input_indices,
            passed_names,
            builtins,
            names,
            scopes,
            props,
            to_nat,
            models,
            to_int,
            prop_types,
            unwritten,
            opened,
        } = &body;
        if !result.diags.is_empty()
            || result.generated_read.is_some()
            || !result.callees.is_empty()
            || !result.exposure.is_empty()
            || result.logical.is_some()
            || !let_hidden.is_empty()
            || !constructions.is_empty()
            || !source_projections.is_empty()
            || !handles.is_empty()
            || !pats.is_empty()
            || !calls.is_empty()
            || !chains.is_empty()
            || !implementations.is_empty()
            || !call_input_indices.is_empty()
            || !passed_names.is_empty()
            || !builtins.is_empty()
            || !names.is_empty()
            || !scopes.is_empty()
            || !props.is_empty()
            || !to_nat.is_empty()
            || !models.is_empty()
            || !to_int.is_empty()
            || !prop_types.is_empty()
            || !unwritten.is_empty()
            || !opened.is_empty()
        {
            return;
        }
        let Some((key, first, start)) = range(reader, f, false) else {
            return;
        };
        self.bodies.insert(
            key.into_owned(),
            Closed {
                first,
                start,
                ret: f.ret,
                params: f.params.iter().map(|p| p.ty).collect(),
                body,
                locals: result.locals,
            },
        );
    }

    pub(super) fn shared(self) -> Option<Arc<Self>> {
        (!self.bodies.is_empty() || !self.helpers.is_empty() || !self.modules.is_empty())
            .then(|| Arc::new(self))
    }

    pub(super) fn place(&self, reader: &Reader<'_>, f: &FnSig) -> Option<FnResult> {
        if self.bodies.is_empty() {
            return None;
        }
        let (key, first, start) = range(reader, f, true)?;
        let original = self.bodies.get(key.as_ref())?;
        if original.ret != f.ret
            || original
                .params
                .iter()
                .copied()
                .ne(f.params.iter().map(|p| p.ty))
        {
            return None;
        }
        let node = |at: u32| first.checked_add(at.checked_sub(original.first)?);
        let byte = |at: u32| start.checked_add(at.checked_sub(original.start)?);
        let mut body = Body {
            local: original.body.local.clone(),
            ..Body::default()
        };
        for (&at, &value) in &original.body.exprs {
            body.exprs.insert(node(at)?, value);
        }
        for (&at, &value) in &original.body.locals {
            body.locals.insert(node(at)?, value);
        }
        let mut locals = original.locals.clone();
        for (span, _, _) in &mut locals {
            *span = Span::new(byte(span.start)?, byte(span.end)?);
        }
        Some(FnResult {
            body: Some(body),
            locals,
            ..Default::default()
        })
    }
}
