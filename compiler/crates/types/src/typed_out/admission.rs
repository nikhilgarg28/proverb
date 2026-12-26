//! Source declarations that cannot be represented by a bodyless Core
//! signature. Check these before export, while the declaration sites,
//! selected callees and source spans are still available.
use super::*;
use crate::constants::NoValue;
use proverb_syntax::{Code, Diagnostic, Span};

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
    for (i, f) in checked.sigs.fns.iter().enumerate() {
        if world.beside_std(f.file) || f.restated_by.is_some() || f.trait_owner.is_some() {
            continue;
        }
        let n = world.file(f.file).parsed.tree.node(f.node);
        if imports.contains(&(f.file, f.node)) {
            if n.child(K::TrustedNote).is_none() {
                untrusted.insert(FnId(i as u32));
            }
        } else if n.child(K::Block).is_none()
            && !world.is_spec_block(f.file)
            // a logical constant's body is its initializer (`const.logical`)
            && n.kind() != K::ConstItem
        {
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
        for (i, f) in checked.sigs.fns.iter().enumerate() {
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
    // A logical constant is checked as the logic fn it is
    // (`const.logical`), and has nothing to emit.
    let logical = |f: Option<crate::FnId>| f.is_some_and(|f| checked.sigs.fns[f.0 as usize].logic);
    let mut values = checked
        .sigs
        .values
        .iter()
        .filter(|(id, _)| !world.beside_std(world.item(**id).file))
        .filter(|(id, _)| !logical(checked.sigs.fn_of_item.get(id).copied()))
        .peekable();
    let sigs = &checked.sigs;
    let mut associated = sigs
        .impls
        .iter()
        .enumerate()
        .filter(|(_, imp)| !world.beside_std(imp.file))
        .flat_map(|(i, imp)| {
            let of = crate::ImplId(i as u32);
            let consts = imp.consts.iter().enumerate();
            consts
                .filter(|(_, c)| !logical(c.function))
                .map(move |(k, _)| (of, k))
        })
        .peekable();
    if values.peek().is_some() || associated.peek().is_some() {
        let foreign = crate::foreign::Values::new(sigs);
        let cx = crate::body_context(crate::Reader::new(resolved), sigs, &foreign, false);
        let mut settle = |file, name, diagnostics: Vec<(FileId, Diagnostic)>, value| {
            if diagnostics.iter().all(|(_, d)| d.is_warning())
                && let Err(why) = value
            {
                errors.push(no_value(file, name, why));
            }
            errors.extend(diagnostics.into_iter().filter(|(_, d)| !d.is_warning()));
        };
        // the statics that each one leads to
        let mut leads = std::collections::HashMap::new();
        for (&id, _) in values {
            let item = world.item(id);
            let value = crate::constants::item_value(&cx.reader, sigs, id);
            if item.kind == ItemKind::Static
                && let Ok(value) = &value
            {
                let mut to = Vec::new();
                value.statics(&mut to);
                if !to.is_empty() {
                    leads.insert(id, to);
                }
            }
            let found = crate::check::check_initializer(&cx, id);
            settle(item.file, item.name_span, found, value.map(drop));
        }
        let circles: Vec<_> = leads
            .keys()
            .filter(|&&id| leads_back(&leads, id))
            .map(|&id| (world.item(id).file, circle(world.item(id))))
            .collect();
        for (id, k) in associated {
            let imp = &sigs.impls[id.0 as usize];
            let decl = cx.reader.node(imp.file, imp.consts[k].node);
            let name = decl
                .child(proverb_syntax::Kind::Ident)
                .map_or(decl.span(), |n| n.span());
            let value = crate::constants::associated_value(&cx.reader, sigs, id, k);
            let found = crate::check::check_associated_constant(&cx, id, k);
            settle(imp.file, name, found, value.map(drop));
        }
        errors.extend(circles);
    }
    errors.sort_by_key(|(file, d)| (file.0, d.primary.span.start));
    // what is wrong in one constant is found again by each that names it
    errors.dedup_by(|(file, d), (other, first)| {
        file == other && d.code == first.code && d.primary.span == first.primary.span
    });
    errors
}

/// Whether the static `id` leads to itself, directly or through others.
fn leads_back(leads: &std::collections::HashMap<ItemId, Vec<ItemId>>, id: ItemId) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![id];
    while let Some(at) = todo.pop() {
        for &to in leads.get(&at).into_iter().flatten() {
            if to == id {
                return true;
            }
            if seen.insert(to) {
                todo.push(to);
            }
        }
    }
    false
}

/// The error for a static whose initializer leads to itself
/// (`types.static`).
fn circle(item: &proverb_resolve::Item) -> Diagnostic {
    let name = &item.name;
    Diagnostic::new(
        crate::codes::NOT_CONSTANT,
        format!("the initializer of `{name}` leads back to `{name}`"),
        item.name_span,
        "the statics that its `Static` handles lead to lead back to this one",
    )
    .note("a static's initializer may lead only to statics that do not lead back to it")
}

/// Why the constant or static named at `name` has no value.
fn no_value(file: FileId, name: Span, why: NoValue) -> (FileId, Diagnostic) {
    match why {
        NoValue::NotConstant(file, at, what) => (
            file,
            Diagnostic::new(
                crate::codes::NOT_CONSTANT,
                format!("{what} is not a constant expression"),
                at,
                "this has a value only while the program runs",
            )
            .note("a constant or a static starts from literals, other constants, operators on them, and tuples, arrays, structs and enums of them"),
        ),
        NoValue::Stops(file, d) => (file, *d),
        NoValue::NoHandle(file, at) => (file, crate::constants::no_handle(at)),
        NoValue::Unsupported => (
            file,
            Diagnostic::new(
                Code(300),
                "the compiler cannot yet emit this initializer",
                name,
                "only literals, other constants, operators on them, and tuples, arrays, structs and enums of them are supported",
            ),
        ),
    }
}
