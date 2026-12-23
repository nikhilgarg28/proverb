//! Source declarations that cannot be represented by a bodyless Core
//! signature. Check these before export, while the declaration sites,
//! selected callees and source spans are still available.
use super::*;
use proverb_syntax::{Code, Diagnostic};

pub fn declaration_errors(
    resolved: &Resolved,
    checked: &crate::Checked,
) -> Vec<(FileId, Diagnostic)> {
    let world = &resolved.world;
    let mut errors = Vec::new();
    let mut imports = HashSet::new();
    for (file, source) in world.files.iter().enumerate() {
        let file = FileId(file as u32);
        if world.beside_std(file) {
            continue;
        }
        for header in source
            .parsed
            .tree
            .root()
            .children()
            .filter(|n| n.kind() == K::ForeignBlock)
        {
            if let Some(items) = header.child(K::ItemList) {
                imports.extend(
                    items
                        .children()
                        .filter(|n| n.kind() == K::FnItem)
                        .map(|n| (file, n.index())),
                );
            }
        }
    }
    let mut untrusted = HashSet::new();
    let first = if world.client_package().is_some() {
        checked.sigs.done_fns
    } else {
        0
    };
    for (i, f) in checked.sigs.fns.indexed_from(first) {
        if world.beside_std(f.file) || f.restated_by.is_some() || f.trait_owner.is_some() {
            continue;
        }
        let n = world.file(f.file).parsed.tree.node(f.node);
        if imports.contains(&(f.file, f.node)) {
            if n.child(K::TrustedNote).is_none() {
                untrusted.insert(FnId(i as u32));
            }
        } else if n.child(K::Block).is_none() && !world.is_spec_block(f.file) {
            errors.push((
                f.file,
                Diagnostic::new(
                    Code(115),
                    "a function declaration needs an implementation",
                    f.name_span,
                    "a signature alone cannot establish its contract",
                ),
            ));
        } else if let Some(block) = n.child(K::Block).filter(|b| crate::check::elided(*b)) {
            errors.push((
                f.file,
                Diagnostic::new(
                    Code(111),
                    "a body to come is allowed only in the standard library",
                    block.span(),
                    "write the body",
                ),
            ));
        }
    }
    if !untrusted.is_empty() {
        // The missing reason belongs to the declaration. Preserve the
        // evidence from every call, including on typed replay. Body maps
        // need not enumerate call sites in source order.
        let mut uses = std::collections::BTreeMap::<u32, Vec<_>>::new();
        for (i, f) in checked.sigs.fns.indexed_from(first) {
            if world.beside_std(f.file) {
                continue;
            }
            let mut check = |at, function: FnId| {
                if untrusted.contains(&function) {
                    let span = world.file(f.file).parsed.tree.node(at).span();
                    uses.entry(function.0).or_default().push((f.file, span));
                }
            };
            if let Some(calls) = &checked.exported_calls {
                for &(at, function) in &calls[i] {
                    check(at, function);
                }
            } else {
                for body in checked.bodies[i].iter().chain(&checked.logical[i]) {
                    for (&at, call) in &body.calls {
                        check(at, call.function);
                    }
                }
            }
        }
        for (id, mut sites) in uses {
            let import = &checked.sigs.fns[id as usize];
            let mut d = Diagnostic::new(
                crate::codes::UNTRUSTED_FOREIGN,
                format!(
                    "cannot call `{}` without a trusted declaration",
                    import.name
                ),
                import.name_span,
                "this import has no trust reason",
            );
            sites.sort_unstable_by_key(|(file, span)| (file.0, span.start, span.end));
            sites.dedup();
            for (file, span) in sites {
                d = if file == import.file {
                    d.also(span, "called here")
                } else {
                    d.related(&world.file(file).source(), span, "called here")
                };
            }
            errors.push((
                import.file,
                d.help("explain in `trusted` why the C function upholds its contract"),
            ));
        }
    }
    // Validate even unused initializers. Constants are substituted at
    // uses. An immutable static gets a declaration and keeps its place.
    let mut values = checked
        .sigs
        .values
        .iter()
        .filter(|(id, _)| !world.beside_std(world.item(**id).file))
        .peekable();
    if values.peek().is_some() {
        let foreign = crate::foreign::Values::new(&checked.sigs);
        let cx = crate::body_context(crate::Reader::new(resolved), &checked.sigs, &foreign, false);
        for (&id, &ty) in values {
            let item = world.item(id);
            let diagnostics = crate::check::check_initializer(&cx, id, ty);
            if diagnostics.iter().all(|(_, d)| d.is_warning())
                && crate::check::literal_initializer(&cx.reader, id).is_none()
            {
                errors.push((
                    item.file,
                    Diagnostic::new(
                        Code(300),
                        "the compiler cannot yet emit this initializer",
                        item.name_span,
                        "only constants and immutable statics initialized by literals or literal constants are supported",
                    ),
                ));
            }
            errors.extend(diagnostics.into_iter().filter(|(_, d)| !d.is_warning()));
        }
    }
    errors.sort_by_key(|(file, d)| (file.0, d.primary.span.start));
    errors
}

/// A clean declaration check can advance across direct body replacements.
/// Imports inspect all call sites and initializers contribute their own
/// obligations, so either requires ordinary validation.
#[derive(Default)]
pub struct DeclarationSession(Option<crate::ExportVersion>);

impl DeclarationSession {
    pub fn check(
        &mut self,
        resolved: &Resolved,
        checked: &crate::Checked,
    ) -> (Vec<(FileId, Diagnostic)>, bool) {
        if let Some(previous) = self.0.take()
            && checked.export_revision.same_headers
            && let Some(changes) = checked.replacements(&previous)
            && changes.iter().all(|change| {
                let (file, node) = change.site;
                resolved
                    .world
                    .file(file)
                    .parsed
                    .tree
                    .node(node)
                    .child(K::Block)
                    .is_some_and(|block| !crate::check::elided(block))
            })
        {
            self.0 = Some(checked.export_version());
            return (Vec::new(), true);
        }
        let errors = declaration_errors(resolved, checked);
        let world = &resolved.world;
        if errors.is_empty()
            && checked
                .sigs
                .values
                .keys()
                .all(|id| world.beside_std(world.item(*id).file))
            && world.files.iter().enumerate().all(|(i, f)| {
                world.beside_std(FileId(i as u32))
                    || f.parsed.tree.root().child(K::ForeignBlock).is_none()
            })
        {
            self.0 = Some(checked.export_version());
        }
        (errors, false)
    }
}
