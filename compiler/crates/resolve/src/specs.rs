//! Module specs (RFC 0051, `mod.spec`): the checks on a module written as
//! `spec mod m` and `impl mod m` that need names but not types. The loader
//! pairs the two blocks into one module and `World::declare` completes each
//! open item of the spec with the implementation's copy; this pass rejects
//! what the rules of chapter 51 forbid. Restated signatures and open
//! structs are compared by type checking.
//!
//! The Lean model of these rules is `lean/Reference/Organization/Specs.lean`.

use crate::organization::{BlockKind, Unloaded};
use crate::package::Vis;
use crate::{Def, FileId, FileNames, ItemId, ModuleId, World, codes};
use proverb_syntax::hash::{FastMap, FastSet};
use proverb_syntax::{Diagnostic, Kind, Node, Span};

/// Whether a file is written inside an implementation: an `impl mod` block,
/// or a module declared, at any depth, inside one (`mod.spec.closed`).
pub(crate) fn inside_implementation(world: &World, mut file: FileId) -> bool {
    loop {
        if let Some(b) = world.spec_blocks.get(&file)
            && b.kind == BlockKind::Implementation
        {
            return true;
        }
        match world.declared_in.get(&file) {
            Some(&(parent, _)) => file = parent,
            None => return false,
        }
    }
}

/// Whether what a name refers to is declared inside an implementation. An
/// open item of a spec, completed by its implementation, is declared by the
/// spec.
fn declared_inside(world: &World, inside: &FastSet<FileId>, def: Def) -> bool {
    let item = |id: ItemId| {
        !world.spec_declarations.contains_key(&id) && inside.contains(&world.item(id).file)
    };
    match def {
        Def::Item(id) | Def::Variant(id, _) => item(id),
        Def::Module(m) => {
            world.module(m).files.iter().all(|f| inside.contains(f))
                && !world.module(m).files.is_empty()
        }
        _ => false,
    }
}

/// Whether `at`, in a file, is in a spec outside every function body:
/// where `mod.spec.closed` applies.
pub(crate) fn in_spec_signature(world: &World, file: FileId, at: Span) -> bool {
    if !world.is_spec_block(file) {
        return false;
    }
    in_signature(&world.file(file).parsed.tree, at)
}

// Member and field lookup ask about one name at a time. Descend only
// through items containing the name, instead of collecting all bodies
// and attributes in the file for each lookup.
fn in_signature(tree: &proverb_syntax::Tree, at: Span) -> bool {
    let contains = |n: Node<'_>| n.span().start <= at.start && at.end <= n.span().end;
    let mut node = tree.root();
    while let Some(child) = node.children().find(|&n| contains(n)) {
        if child.kind() == Kind::FnItem
            && let Some(body) = child.child(Kind::Block)
            && (contains(body) || body_attrs(child).any(contains))
        {
            return false;
        }
        node = child;
    }
    true
}

/// Whether a trait is declared inside an implementation, or, in a
/// module's spec, in scope for member lookup only through imports written
/// inside one (`mod.spec.closed`). Says which.
pub(crate) fn implementation_trait(
    world: &World,
    module: ModuleId,
    trait_id: ItemId,
) -> Option<&'static str> {
    let item = world.item(trait_id);
    if !world.spec_declarations.contains_key(&trait_id) && inside_implementation(world, item.file) {
        return Some("declared");
    }
    world
        .imports
        .implementation_traits
        .get(&module)
        .is_some_and(|t| t.contains(&trait_id))
        .then_some("imported")
}

/// The spans of the bodies of the functions written in a tree: those of
/// every function, or those of functions that are not logic functions.
fn bodies(tree: &proverb_syntax::Tree, logic_too: bool) -> Vec<Span> {
    tree.all()
        .filter(|n| n.kind() == Kind::FnItem)
        .filter(|n| logic_too || n.child(Kind::Logic).is_none())
        .filter_map(|n| n.child(Kind::Block))
        .map(|b| b.span())
        .collect()
}

fn within(spans: &[Span], at: Span) -> bool {
    spans.iter().any(|s| s.start <= at.start && at.end <= s.end)
}

/// The attributes written with a body, such as `#[decreases]`
/// (`mod.spec.restate`): the names in them are the body's.
fn body_attributes(tree: &proverb_syntax::Tree) -> Vec<Span> {
    tree.all()
        .filter(|n| n.kind() == Kind::FnItem && n.child(Kind::Block).is_some())
        .flat_map(body_attrs)
        .map(|a| a.span())
        .collect()
}

fn body_attrs(n: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    n.children()
        .filter(|a| a.kind() == Kind::Attr && proverb_syntax::decreases_measure(*a).is_some())
}

/// The module name a `spec mod` or `impl mod` declaration writes, and where.
fn declared_name(world: &World, (file, at): (FileId, Span)) -> (&str, Span) {
    let text = &world.file(file).text;
    (&text[at.start as usize..at.end as usize], at)
}

struct Report<'a> {
    files: &'a mut [FileNames],
}

impl Report<'_> {
    fn push(&mut self, file: FileId, d: Diagnostic) {
        self.files[file.0 as usize].diags.push(d);
    }
}

/// Every rule on the spec blocks of the crates being resolved.
///
/// The files before `done_files` belong to the resolved library, which
/// reported on its own specs. No spec has its implementation in another
/// crate, so a client without specs has nothing to check.
pub(crate) fn report(world: &World, files: &mut [FileNames], done_files: usize) {
    if world
        .spec_blocks
        .keys()
        .all(|f| (f.0 as usize) < done_files)
    {
        return;
    }
    let inside: FastSet<FileId> = (0..world.files.len() as u32)
        .map(FileId)
        .filter(|&f| inside_implementation(world, f))
        .collect();
    let mut out = Report { files };
    pairing(world, &mut out);
    let specs: Vec<FileId> = world
        .spec_blocks
        .iter()
        .filter(|(_, b)| b.kind == BlockKind::Spec)
        .map(|(&f, _)| f)
        .collect();
    for &spec in &specs {
        spec_items(world, spec, &mut out);
        closed(world, &inside, spec, &mut out);
        unfolds(world, &inside, spec, &mut out);
    }
    for (&file, block) in &world.spec_blocks {
        if block.kind == BlockKind::Implementation && block.unloaded.is_none() {
            no_visibility(world, file, &mut out);
        }
    }
    placement(world, &inside, &mut out);
    written_again(world, &mut out);
    marks(world, &mut out);
    for &file in &inside {
        private(world, file, &mut out);
    }
    completeness(world, &specs, &mut out);
}

/// `mod.spec`, `mod.spec.syntax`: one spec, at most one implementation,
/// none without a spec, not the spec's file.
fn pairing(world: &World, out: &mut Report) {
    for block in world.spec_blocks.values() {
        let Some(why) = block.unloaded else { continue };
        let (name, at) = declared_name(world, block.declared);
        let (message, label) = match why {
            Unloaded::NoSpec => (
                format!("no spec mod `{name}` in this module"),
                "an implementation with no spec beside it",
            ),
            Unloaded::SecondImplementation => (
                format!("`{name}` already has an implementation"),
                "a second implementation",
            ),
            Unloaded::SameFile => (
                format!("the spec and the implementation of `{name}` load the same file"),
                "loads the spec's file",
            ),
        };
        let mut d = Diagnostic::new(codes::SPEC_PAIRING, message, at, label);
        d = match why {
            Unloaded::NoSpec => d
                .note("an `impl mod` completes the `spec mod` of the same name declared in the same module")
                .help(format!("declare `spec mod {name}` here, or write a plain `mod {name}`")),
            Unloaded::SecondImplementation => d.note(
                "a module has at most one active implementation; configuration may select one of several",
            ),
            Unloaded::SameFile => d.help(format!(
                "load the implementation from its own file, e.g. `#[path = \"{name}_impl.prvb\"] impl mod {name};`"
            )),
        };
        out.push(block.declared.0, d);
    }
    // two specs of one name, or a plain module beside a spec, are two
    // declarations of one name (`mod.names.collision`)
    let mut by_module: FastMap<ModuleId, Vec<FileId>> = FastMap::default();
    for (&file, block) in &world.spec_blocks {
        if block.kind == BlockKind::Spec {
            by_module
                .entry(world.file(file).module)
                .or_default()
                .push(file);
        }
    }
    for (module, mut specs) in by_module {
        specs.sort_by_key(|f| f.0);
        let plain = world
            .module(module)
            .files
            .iter()
            .any(|f| !world.spec_blocks.contains_key(f));
        for &second in specs.iter().skip(usize::from(!plain)) {
            let block = &world.spec_blocks[&second];
            let (name, at) = declared_name(world, block.declared);
            out.push(
                block.declared.0,
                Diagnostic::new(
                    codes::DECLARED_TWICE,
                    format!("the module `{name}` is declared twice"),
                    at,
                    "a second declaration of the module",
                )
                .note("a module is declared once, as `mod`, or as one `spec mod` with at most one `impl mod`"),
            );
        }
    }
}

/// `mod.spec.items`: a spec holds no plain `mod` and no `impl mod`; an
/// `extern` struct is written whole.
fn spec_items(world: &World, spec: FileId, out: &mut Report) {
    let f = world.file(spec);
    for item in f.parsed.tree.root().children() {
        let name = || {
            item.children()
                .filter(|c| c.kind() == Kind::Ident)
                .last()
                .map_or(item.span(), |n| n.span())
        };
        match item.kind() {
            Kind::StructItem
                if item.child(Kind::Extern).is_some()
                    && item
                        .child(Kind::FieldList)
                        .is_some_and(|l| l.child(Kind::Elided).is_some()) =>
            {
                out.push(
                    spec,
                    Diagnostic::new(
                        codes::SPEC_ITEMS,
                        "an `extern` struct is written whole in the spec",
                        name(),
                        "an `extern` struct with hidden fields",
                    )
                    .note("C code sees the whole layout of an `extern` struct"),
                )
            }
            _ => {}
        }
    }
}

/// Where blocks and modules are declared: a spec holds no plain `mod` and
/// no `impl mod` (`mod.spec.items`); no `spec mod` is written inside an
/// implementation (`mod.spec.private`).
fn placement(world: &World, inside: &FastSet<FileId>, out: &mut Report) {
    for (&file, &(parent, at)) in &world.declared_in {
        let block = world.spec_blocks.get(&file).map(|b| b.kind);
        let parent_spec = world
            .spec_blocks
            .get(&parent)
            .is_some_and(|b| b.kind == BlockKind::Spec);
        let d = match block {
            None if parent_spec => Diagnostic::new(
                codes::SPEC_ITEMS,
                "a child module of a spec is written `spec mod`",
                at,
                "a plain module in a spec",
            )
            .help("write `spec mod` here, and its implementation in the enclosing module's implementation"),
            Some(BlockKind::Implementation) if parent_spec => Diagnostic::new(
                codes::SPEC_ITEMS,
                "an implementation block is not written in a spec",
                at,
                "an `impl mod` in a spec",
            )
            .help("write it in the enclosing module's implementation"),
            Some(BlockKind::Spec) if inside.contains(&parent) => Diagnostic::new(
                codes::SPEC_PRIVATE,
                "a `spec mod` is not written inside an implementation",
                at,
                "a spec inside an implementation",
            )
            .help("write the module as a plain `mod`"),
            _ => continue,
        };
        out.push(parent, d);
    }
}

/// `mod.spec.closed`: outside function bodies nothing written in a spec
/// refers to a declaration or an import written inside an implementation.
fn closed(world: &World, inside: &FastSet<FileId>, spec: FileId, out: &mut Report) {
    let f = world.file(spec);
    let mut exempt = bodies(&f.parsed.tree, true);
    exempt.extend(body_attributes(&f.parsed.tree));
    let names = &out.files[spec.0 as usize];
    // (where, name, found through an import of the implementation)
    let mut found: Vec<(Span, String, bool)> = Vec::new();
    for &(token, leaf) in &names.import_uses {
        let at = f.parsed.tree.node(token).span();
        let (from, _) = world.imports.places[leaf];
        if !within(&exempt, at) && inside.contains(&from) {
            found.push((
                at,
                f.text[at.start as usize..at.end as usize].to_string(),
                true,
            ));
        }
    }
    for u in &names.uses {
        let at = f.parsed.tree.node(u.at).span();
        if !within(&exempt, at) && declared_inside(world, inside, u.def) {
            found.push((
                at,
                f.text[at.start as usize..at.end as usize].to_string(),
                false,
            ));
        }
    }
    found.sort_by_key(|(at, _, _)| at.start);
    found.dedup_by_key(|(at, _, _)| at.start);
    for (at, name, imported) in found {
        let how = if imported { "imported" } else { "declared" };
        out.push(
            spec,
            Diagnostic::new(
                codes::SPEC_CLOSED,
                format!("`{name}` is {how} in the implementation"),
                at,
                "a spec names this outside a function body",
            )
            .note("a spec is checked without its implementation, so its signatures, fields and constants name only what the spec or other modules declare")
            .help(format!("declare `{name}` in the spec, or use it only in a function body")),
        );
    }
}

/// The limit on `unfold!` (`mod.spec.final`): outside the bodies of
/// functions that are not logic functions, an `unfold!` in a spec opens no
/// body written inside an implementation, and no body of a spec that names
/// a declaration written there.
fn unfolds(world: &World, inside: &FastSet<FileId>, spec: FileId, out: &mut Report) {
    let f = world.file(spec);
    let exempt = bodies(&f.parsed.tree, false);
    for unfold in f.parsed.tree.all().filter(|n| n.kind() == Kind::UnfoldExpr) {
        if within(&exempt, unfold.span()) {
            continue;
        }
        let Some(callee) = unfold
            .child(Kind::CallExpr)
            .and_then(|c| c.child(Kind::PathExpr))
            .and_then(|p| p.children().filter(|n| n.kind() == Kind::PathSeg).last())
            .and_then(|seg| seg.child(Kind::Ident))
        else {
            continue;
        };
        let Some(Def::Item(target)) = definition(&out.files[spec.0 as usize], callee.index())
        else {
            continue;
        };
        let item = world.item(target);
        let name = callee.text(&f.text);
        let body_inside =
            world.spec_declarations.contains_key(&target) || inside.contains(&item.file);
        let names_inside_name: Option<String> = if body_inside {
            None
        } else {
            let tf = world.file(item.file);
            let decl = tf.parsed.tree.node(item.node);
            decl.child(Kind::Block).and_then(|body| {
                // the declaration itself, not the module on the way to it
                out.files[item.file.0 as usize]
                    .uses
                    .iter()
                    .filter(|u| {
                        within(&[body.span()], tf.parsed.tree.node(u.at).span())
                            && declared_inside(world, inside, u.def)
                    })
                    .max_by_key(|u| (!matches!(u.def, Def::Module(_)), u.at))
                    .map(|u| tf.parsed.tree.node(u.at).text(&tf.text).to_string())
            })
        };
        let names_inside = names_inside_name.is_some();
        if body_inside || names_inside {
            let message = if body_inside {
                format!("the body of `{name}` is not written in the spec")
            } else {
                format!(
                    "the body of `{name}` names `{}`, which is declared in the implementation",
                    names_inside_name.unwrap_or_default()
                )
            };
            out.push(
                spec,
                Diagnostic::new(codes::SPEC_FINAL, message, unfold.span(), "opened here")
                    .note("what an `unfold!` in a spec opens is shown to callers, so it may not depend on the implementation")
                    .help(format!("write the body of `{name}` in the spec, naming only what the spec declares, or open it inside a function body")),
            );
        }
    }
}

/// `mod.spec.restate`: nothing written directly in an implementation has a
/// visibility: its items, their fields, and the members of its `impl`s.
fn no_visibility(world: &World, file: FileId, out: &mut Report) {
    let f = world.file(file);
    for item in f.parsed.tree.root().children() {
        let mut found: Vec<(Node<'_>, &str)> = Vec::new();
        if let Some(v) = item.child(Kind::Vis) {
            found.push((v, "an item"));
        }
        if let Some(list) = item.child(Kind::FieldList) {
            for field in list.children().filter(|c| c.kind() == Kind::Field) {
                if let Some(v) = field.child(Kind::Vis) {
                    found.push((v, "a field"));
                }
            }
        }
        if item.kind() == Kind::ImplItem
            && let Some(list) = item.child(Kind::ItemList)
        {
            for member in list.children() {
                if let Some(v) = member.child(Kind::Vis) {
                    found.push((v, "a member"));
                }
            }
        }
        for (v, what) in found {
            out.push(
                file,
                Diagnostic::new(
                    codes::SPEC_RESTATE,
                    format!("{what} in an implementation block takes no visibility"),
                    v.span(),
                    "a visibility written in the implementation",
                )
                .note("what the spec declares has the visibility the spec writes; everything else in the implementation is private to the module")
                .fix("remove the visibility", v.span(), ""),
            );
        }
    }
}

/// `mod.spec.restate`: `trusted "reason"`, `const` and `extern` are part of a
/// function's signature, written in the spec and repeated by the
/// implementation's copy. The rest of the signature is compared by type
/// checking.
fn marks(world: &World, out: &mut Report) {
    let mut completions: Vec<_> = world.completions.iter().collect();
    completions.sort_by_key(|((f, n), _)| (f.0, *n));
    for (&own, &spec) in completions {
        same_marks(world, own, spec, out);
    }
}

/// `trusted "reason"`, `const` and `extern` on an open function's copy, as the spec
/// writes them (`mod.spec.restate`).
fn same_marks(
    world: &World,
    (file, node): (FileId, u32),
    (spec_file, spec_node): (FileId, u32),
    out: &mut Report,
) {
    {
        let f = world.file(file);
        let s = world.file(spec_file);
        let (own, spec) = (f.parsed.tree.node(node), s.parsed.tree.node(spec_node));
        if own.kind() != Kind::FnItem {
            return;
        }
        let mark = |n: Node<'_>, text: &str| {
            let trusted = n.child(Kind::TrustedNote).map(|t| {
                t.text(text)
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ")
            });
            (trusted, n.child(Kind::Extern).is_some())
        };
        let ((own_trust, own_extern), (spec_trust, spec_extern)) =
            (mark(own, &f.text), mark(spec, &s.text));
        let differs = own.child(Kind::Const).is_some() != spec.child(Kind::Const).is_some();
        let why = if own_trust != spec_trust {
            match (&spec_trust, &own_trust) {
                (Some(_), None) => "the spec marks it `trusted`, and the implementation does not",
                (None, Some(_)) => "the implementation marks it `trusted`, and the spec does not",
                _ => "the spec and the implementation give different reasons for `trusted`",
            }
        } else if differs {
            if spec.child(Kind::Const).is_some() {
                "the spec marks it `const`, and the implementation does not"
            } else {
                "the implementation marks it `const`, and the spec does not"
            }
        } else if own_extern != spec_extern {
            if spec_extern {
                "the spec marks it `extern`, and the implementation does not"
            } else {
                "the implementation marks it `extern`, and the spec does not"
            }
        } else {
            return;
        };
        let Some(name) = own.child(Kind::Ident) else {
            return;
        };
        let d = Diagnostic::new(
            codes::SPEC_RESTATE,
            format!(
                "the signature of `{}` differs from the spec",
                name.text(&f.text)
            ),
            name.span(),
            "restated here",
        )
        .note(why);
        let d = if differs && own_trust == spec_trust {
            d.help("write `const` on both declarations or on neither")
        } else {
            d.note("`trusted \"reason\"` and `extern` are part of the signature: the spec writes them and the implementation repeats them")
        };
        let at = spec.child(Kind::Ident).map_or(spec.span(), |n| n.span());
        let d = if spec_file == file {
            d.also(at, "the spec's declaration")
        } else {
            d.related(&s.source(), at, "the spec's declaration")
        };
        out.push(file, d);
    }
}

/// `mod.spec.final`: a complete item is written once, in the spec.
fn written_again(world: &World, out: &mut Report) {
    for &(file, node, spec_item) in &world.written_again {
        let f = world.file(file);
        let n = f.parsed.tree.node(node);
        let Some(name) = n.child(Kind::Ident) else {
            continue;
        };
        let text = name.text(&f.text);
        let spec = world.item(spec_item);
        let completed = world.spec_declarations.contains_key(&spec_item);
        let sf = world.file(
            world
                .spec_declarations
                .get(&spec_item)
                .map_or(spec.file, |d| d.0),
        );
        let spec_node = sf.parsed.tree.node(
            world
                .spec_declarations
                .get(&spec_item)
                .map_or(spec.node, |d| d.1),
        );
        let message = if completed {
            format!("`{text}` is already completed by this implementation")
        } else if spec_node.kind() == Kind::FnItem && spec_node.child(Kind::Block).is_some() {
            format!("`{text}` has its body in the spec")
        } else {
            format!("`{text}` is complete in the spec")
        };
        let mut d = Diagnostic::new(codes::SPEC_FINAL, message, name.span(), "written again here")
            .note("an item the spec writes whole is written once, and the implementation completes only what the spec leaves open");
        if spec.file == file {
            d = d.also(spec.name_span, "the spec's declaration");
        }
        out.push(file, d);
    }
}

/// The outermost module with a spec that a file is in.
fn outermost_spec_module(world: &World, mut file: FileId) -> Option<ModuleId> {
    let mut found = None;
    loop {
        if world.spec_blocks.contains_key(&file) {
            found = Some(world.file(file).module);
        }
        match world.declared_in.get(&file) {
            Some(&(parent, _)) => file = parent,
            None => return found,
        }
    }
}

/// Whether a visibility written in `module` reaches outside `owner`.
fn wider_than(world: &World, vis: Vis, module: ModuleId, owner: ModuleId) -> bool {
    match vis {
        Vis::File | Vis::Module => false,
        Vis::Public | Vis::Package => true,
        Vis::Ancestor(levels) => {
            let depth = world.module(module).path.len().saturating_sub(levels);
            depth < world.module(owner).path.len()
        }
    }
}

/// Resolution sorts uses by token, including after merging imports.
/// Keep the final entry for a token, as collecting into a map would.
fn definition(names: &FileNames, token: u32) -> Option<Def> {
    let end = names.uses.partition_point(|u| u.at <= token);
    names.uses[..end]
        .last()
        .filter(|u| u.at == token)
        .map(|u| u.def)
}

/// The item the last segment of a path type names.
fn path_item(names: &FileNames, ty: Node<'_>) -> Option<ItemId> {
    if ty.kind() != Kind::PathType {
        return None;
    }
    let last = ty
        .children()
        .filter(|c| c.kind() == Kind::PathSeg)
        .last()?
        .child(Kind::Ident)?;
    match definition(names, last.index()) {
        Some(Def::Item(id)) => Some(id),
        _ => None,
    }
}

/// The types an `impl` block's head writes: the trait, if any, then the
/// implementing type.
fn head_types(n: Node<'_>) -> Vec<Node<'_>> {
    n.children().filter(|c| c.kind().is_type_node()).collect()
}

/// The `impl` declared in the module's spec that a block written directly
/// in its implementation restates: the same trait, or none, the same
/// implementing type, and the same bounds, as written. A spec may declare
/// several `impl`s for one type that differ in their bounds alone. When none
/// has the block's bounds, the first for the type is the one compared with,
/// so the difference is reported there.
pub(crate) fn declared_impl(world: &World, file: FileId, n: Node<'_>) -> Option<(FileId, u32)> {
    let f = world.file(file);
    let trait_impl = n.child(Kind::For).is_some();
    let heads = written(head_types(n), &f.text);
    let bounds = written(head_bounds(n), &f.text);
    let candidates = || {
        let module = world.module(f.module);
        let specs = module.files.iter().copied().filter(|spec| {
            world
                .spec_blocks
                .get(spec)
                .is_some_and(|b| b.kind == BlockKind::Spec)
        });
        specs.flat_map(|spec| {
            let root = world.file(spec).parsed.tree.root();
            root.children().map(move |d| (spec, d))
        })
    };
    let same_head = |&(spec, d): &(FileId, Node<'_>)| {
        d.kind() == Kind::ImplItem
            && d.child(Kind::For).is_some() == trait_impl
            && written(head_types(d), &world.file(spec).text) == heads
    };
    let same_bounds =
        |&(spec, d): &(FileId, Node<'_>)| written(head_bounds(d), &world.file(spec).text) == bounds;
    let mut same = candidates().filter(same_head);
    let first = same.next()?;
    let exact = std::iter::once(first).chain(same).find(same_bounds);
    let (spec, d) = exact.unwrap_or(first);
    Some((spec, d.index()))
}

/// The generic parameters and the where-clause of an `impl` block.
fn head_bounds(n: Node<'_>) -> Vec<Node<'_>> {
    n.children()
        .filter(|c| matches!(c.kind(), Kind::Generics | Kind::WhereClause))
        .collect()
}

/// The text of each node, with every run of white space as one space.
fn written(nodes: Vec<Node<'_>>, text: &str) -> Vec<String> {
    let one = |x: Node<'_>| {
        x.text(text)
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    };
    nodes.into_iter().map(one).collect()
}

/// The member of the `impl` a spec declares that a member of a block
/// written directly in the implementation restates: the one of the same
/// name.
fn declared_member(
    world: &World,
    file: FileId,
    block: Node<'_>,
    member: Node<'_>,
) -> Option<(FileId, u32)> {
    let f = world.file(file);
    let name = member.child(Kind::Ident)?.text(&f.text);
    let (spec, declared) = declared_impl(world, file, block)?;
    let s = world.file(spec);
    s.parsed
        .tree
        .node(declared)
        .child(Kind::ItemList)?
        .children()
        .filter(|m| m.kind() == Kind::FnItem)
        .find(|m| {
            m.child(Kind::Ident)
                .is_some_and(|i| i.text(&s.text) == name)
        })
        .map(|m| (spec, m.index()))
}

/// `mod.spec.private`: what, written anywhere inside an implementation and
/// not declared in a spec, other modules could use.
fn private(world: &World, file: FileId, out: &mut Report) {
    let f = world.file(file);
    let root = f.parsed.tree.root();
    let module_path = &world.module(f.module).path[1..];
    let mut found: Vec<(Span, String, &str)> = Vec::new();
    for n in f.parsed.tree.all() {
        match n.kind() {
            Kind::ForeignBlock => found.push((
                n.child(Kind::Import).map_or(n.span(), |c| c.span()),
                "a C import block is written in the spec".into(),
                "a C import block in the implementation",
            )),
            Kind::FnItem if n.child(Kind::TrustedNote).is_some() => {
                let completes = world.completions.contains_key(&(file, n.index()));
                // a member of a restating block that the declared `impl`
                // lists has its marks compared with the spec's member
                let restating_member = world.spec_blocks.contains_key(&file)
                    && root.children().any(|top| {
                        top.kind() == Kind::ImplItem
                            && top
                                .child(Kind::ItemList)
                                .is_some_and(|l| l.children().any(|m| m.index() == n.index()))
                            && declared_member(world, file, top, n).is_some()
                    });
                let in_import = f.parsed.tree.all().any(|b| {
                    b.kind() == Kind::ForeignBlock
                        && b.span().start <= n.span().start
                        && n.span().end <= b.span().end
                });
                if !completes && !restating_member && !in_import {
                    let name = n.child(Kind::Ident).map_or("", |i| i.text(&f.text));
                    found.push((
                        n.child(Kind::Ident).map_or(n.span(), |i| i.span()),
                        format!("declare the trusted function `{name}` in the spec"),
                        "a trusted function the spec does not declare",
                    ));
                }
            }
            _ => {}
        }
        // an unrestricted `pub extern` declaration publishes a symbol or a
        // header declaration
        if n.child(Kind::Extern).is_some()
            && let Some(v) = n.child(Kind::Vis)
            && Vis::in_module(v, &f.text, module_path) == Some(Vis::Public)
        {
            found.push((
                n.child(Kind::Ident).map_or(n.span(), |i| i.span()),
                "a `pub extern` declaration is written in the spec".into(),
                "publishes a C symbol or header declaration",
            ));
        }
    }
    for (at, message, label) in found {
        out.push(
            file,
            Diagnostic::new(codes::SPEC_PRIVATE, message, at, label).note(
                "what an implementation adds is private to the module; what other modules can use or observe is declared in the spec",
            ),
        );
    }
}

/// `mod.spec.private` for an `impl` block written inside an implementation
/// that declares none of the spec: an implementation of a trait, or an
/// inherent member visible outside the module. Type checking says whether
/// the implementing type, after transparent aliases and associated types
/// are replaced by their values, has as its outermost constructor a type
/// declared inside an implementation (`head_inside`).
pub(crate) fn private_impls(
    world: &World,
    files: &[FileNames],
    blocks: &[(FileId, u32, bool)],
) -> Vec<(FileId, Diagnostic)> {
    if blocks.is_empty() {
        return Vec::new();
    }
    let inside: FastSet<FileId> = (0..world.files.len() as u32)
        .map(FileId)
        .filter(|&f| inside_implementation(world, f))
        .collect();
    blocks
        .iter()
        .flat_map(|&(file, node, head_inside)| {
            private_impl(world, files, &inside, file, node, head_inside)
                .into_iter()
                .map(move |d| (file, d))
        })
        .collect()
}

fn private_impl(
    world: &World,
    files: &[FileNames],
    inside: &FastSet<FileId>,
    file: FileId,
    node: u32,
    head_inside: bool,
) -> Vec<Diagnostic> {
    let f = world.file(file);
    let n = f.parsed.tree.node(node);
    let names = &files[file.0 as usize];
    let declared_inside_item = |id: ItemId| {
        !world.spec_declarations.contains_key(&id) && inside.contains(&world.item(id).file)
    };
    let owner = outermost_spec_module(world, file).unwrap_or(f.module);
    let module_path = &world.module(f.module).path[1..];
    let mut found: Vec<(Span, String, &str)> = Vec::new();
    let types = head_types(n);
    let trait_impl = n.child(Kind::For).is_some();
    if trait_impl {
        let (Some(tr), Some(head)) = (types.first(), types.get(1)) else {
            return Vec::new();
        };
        let trait_inside = path_item(names, *tr).is_some_and(declared_inside_item);
        // a type of the implementation inside a head other modules can
        // name: the impl cannot be declared, since the spec cannot name it
        if trait_inside || head_inside {
            return Vec::new();
        }
        // The subtree occupies a contiguous interval of token indices.
        let first = names.uses.partition_point(|u| u.at < head.index());
        let hidden_argument = names.uses[first..]
            .iter()
            .take_while(|u| u.at < head.end_index())
            .any(|u| declared_inside(world, inside, u.def));
        if hidden_argument {
            let t = head.text(&f.text);
            let cut = t
                .split('<')
                .next()
                .unwrap_or(t)
                .rfind("::")
                .map_or(0, |i| i + 2);
            let trait_text = tr.text(&f.text);
            let trait_cut = trait_text.rfind("::").map_or(0, |i| i + 2);
            found.push((
                n.child(Kind::Impl).map_or(n.span(), |c| c.span()),
                format!(
                    "`impl {} for {}` is for a type other modules can name",
                    &trait_text[trait_cut..],
                    &t[cut..]
                ),
                "an implementation for a type other modules can name",
            ));
        } else {
            // the type as written, without the path that leads to it
            let text = |x: Node<'_>| {
                let t = x.text(&f.text);
                let base = t.split('<').next().unwrap_or(t);
                let cut = base.rfind("::").map_or(0, |i| i + 2);
                t[cut..].to_string()
            };
            found.push((
                n.child(Kind::Impl).map_or(n.span(), |c| c.span()),
                format!(
                    "declare `impl {} for {}` in the spec",
                    text(*tr),
                    text(*head)
                ),
                "an implementation of a trait the spec does not declare",
            ));
        }
    } else {
        if head_inside {
            return Vec::new();
        }
        for member in n
            .child(Kind::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
        {
            let Some(v) = member.child(Kind::Vis) else {
                continue;
            };
            let Some(vis) = Vis::in_module(v, &f.text, module_path) else {
                continue;
            };
            if wider_than(world, vis, f.module, owner) {
                let name = member.child(Kind::Ident).map_or("", |i| i.text(&f.text));
                found.push((
                    member
                        .child(Kind::Ident)
                        .map_or(member.span(), |i| i.span()),
                    format!("declare `{name}` in the spec"),
                    "a member visible outside the module",
                ));
            }
        }
    }
    found
        .into_iter()
        .map(|(at, message, label)| {
            Diagnostic::new(codes::SPEC_PRIVATE, message, at, label).note(
                "what an implementation adds is private to the module; what other modules can use or observe is declared in the spec",
            )
        })
        .collect()
}

/// `mod.spec.complete`: an implementation completes every open item of its
/// spec, and every nested spec that has one; a spec with an open item and
/// no implementation is an incomplete module, reported once, at the
/// outermost such module.
/// The open members of the `impl`s a spec declares that no `impl` block of
/// the implementation restates (`mod.spec.complete`), and each member a
/// restating block writes again that the declared `impl` has complete
/// (`mod.spec.final`), reported.
fn open_members(world: &World, spec: FileId, out: &mut Report) -> Vec<(Span, String)> {
    let f = world.file(spec);
    fn members(n: Node<'_>) -> Vec<Node<'_>> {
        n.child(Kind::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|m| m.kind() == Kind::FnItem)
            .collect()
    }
    // what the implementation's restating blocks write, by the declared
    // `impl`'s node: (file, member name, where)
    let mut written: FastMap<u32, Vec<(FileId, String, Span, u32)>> = FastMap::default();
    for &file in &world.module(f.module).files {
        if world
            .spec_blocks
            .get(&file)
            .is_none_or(|b| b.kind != BlockKind::Implementation)
        {
            continue;
        }
        let g = world.file(file);
        for n in g.parsed.tree.root().children() {
            if n.kind() != Kind::ImplItem {
                continue;
            }
            let Some((declared_file, declared)) = declared_impl(world, file, n) else {
                continue;
            };
            if declared_file != spec {
                continue;
            }
            for m in members(n) {
                if let Some(name) = m.child(Kind::Ident) {
                    written.entry(declared).or_default().push((
                        file,
                        name.text(&g.text).to_string(),
                        name.span(),
                        m.index(),
                    ));
                }
            }
        }
    }
    let mut open = Vec::new();
    for n in f.parsed.tree.root().children() {
        if n.kind() != Kind::ImplItem {
            continue;
        }
        let restated = written.get(&n.index());
        for m in members(n) {
            let Some(name) = m.child(Kind::Ident) else {
                continue;
            };
            let text = name.text(&f.text);
            let again: Vec<_> = restated
                .into_iter()
                .flatten()
                .filter(|(_, w, _, _)| w == text)
                .collect();
            if !crate::package::open_declaration(m, world.in_std(f.module)) {
                for &&(file, _, at, _) in &again {
                    out.push(
                        file,
                        Diagnostic::new(
                            codes::SPEC_FINAL,
                            format!("`{text}` is complete in the spec"),
                            at,
                            "written again here",
                        )
                        .note("a member that is complete in the declared `impl` is written once, in the spec"),
                    );
                }
            } else if again.is_empty() {
                open.push((name.span(), text.to_string()));
            } else {
                for &&(file, _, _, node) in &again {
                    same_marks(world, (file, node), (spec, m.index()), out);
                }
            }
        }
    }
    open
}

fn completeness(world: &World, specs: &[FileId], out: &mut Report) {
    let implemented = |module: ModuleId| {
        world.module(module).files.iter().any(|f| {
            world
                .spec_blocks
                .get(f)
                .is_some_and(|b| b.kind == BlockKind::Implementation && b.unloaded.is_none())
        })
    };
    for &spec in specs {
        let f = world.file(spec);
        let module = f.module;
        let completed: FastSet<u32> = world
            .spec_declarations
            .values()
            .filter(|(file, _)| *file == spec)
            .map(|(_, node)| *node)
            .collect();
        let mut open: Vec<(Span, String)> = f
            .parsed
            .tree
            .root()
            .children()
            .filter(|n| {
                crate::package::open_declaration(*n, world.in_std(module))
                    && !completed.contains(&n.index())
            })
            .filter_map(|n| {
                n.child(Kind::Ident)
                    .map(|i| (i.span(), i.text(&f.text).to_string()))
            })
            .collect();
        open.extend(open_members(world, spec, out));
        if implemented(module) {
            for (at, name) in open {
                out.push(
                    spec,
                    Diagnostic::new(
                        codes::SPEC_COMPLETE,
                        format!("`{name}` is not completed by the implementation"),
                        at,
                        "open in the spec",
                    )
                    .help(format!("write `{name}` whole in the implementation")),
                );
            }
            continue;
        }
        if open.is_empty() && !nested_open(world, module) {
            continue;
        }
        let declared = world.spec_blocks[&spec].declared;
        let (name, at) = declared_name(world, declared);
        let parent_spec = world
            .spec_blocks
            .get(&declared.0)
            .is_some_and(|b| b.kind == BlockKind::Spec);
        let parent_implemented = implemented(world.file(declared.0).module);
        // a crate other than the one checked is used as a dependency
        let dependency = world.module(module).package != world.root_package();
        if !parent_spec && dependency {
            out.push(
                declared.0,
                Diagnostic::new(
                    codes::INCOMPLETE_CRATE,
                    format!("the module `{name}` has no implementation"),
                    at,
                    "a spec with open items, in a crate used as a dependency",
                )
                .note("a crate with a module that has no implementation is checked, and is not built, tested, run or used as a dependency"),
            );
        } else if parent_spec && parent_implemented {
            out.push(
                declared.0,
                Diagnostic::new(
                    codes::SPEC_COMPLETE,
                    format!("`{name}` is not completed by the implementation"),
                    at,
                    "a nested spec with open items",
                )
                .help(format!(
                    "write `impl mod {name}` in the enclosing module's implementation"
                )),
            );
        } else if !parent_spec {
            out.push(
                declared.0,
                Diagnostic::new(
                    codes::INCOMPLETE_MODULE,
                    format!("the module `{name}` has no implementation"),
                    at,
                    "a spec with open items",
                )
                .note("uses of the module are checked against its spec; the package is not built, tested or run until the implementation is written"),
            );
        }
    }
}

/// The outermost modules with a spec that has an open item and no
/// implementation: where each is declared, and its name.
pub(crate) fn incomplete_modules(world: &World) -> Vec<(FileId, Span, String)> {
    let mut out = Vec::new();
    for (&spec, block) in &world.spec_blocks {
        if block.kind != BlockKind::Spec {
            continue;
        }
        let module = world.file(spec).module;
        let implemented = world.module(module).files.iter().any(|f| {
            world
                .spec_blocks
                .get(f)
                .is_some_and(|b| b.kind == BlockKind::Implementation && b.unloaded.is_none())
        });
        let declared = block.declared;
        let parent_spec = world
            .spec_blocks
            .get(&declared.0)
            .is_some_and(|b| b.kind == BlockKind::Spec);
        if implemented || parent_spec {
            continue;
        }
        let root = world.file(spec).parsed.tree.root();
        if root.children().any(|n| has_open(n, world.in_std(module))) || nested_open(world, module)
        {
            let (name, at) = declared_name(world, declared);
            out.push((declared.0, at, name.to_string()));
        }
    }
    out.sort_by_key(|(f, at, _)| (f.0, at.start));
    out
}

/// Whether a declaration of a spec is open, or is an `impl` with an open
/// member.
fn has_open(n: Node<'_>, in_std: bool) -> bool {
    crate::package::open_declaration(n, in_std)
        || n.kind() == Kind::ImplItem
            && n.child(Kind::ItemList).is_some_and(|l| {
                l.children().any(|m| {
                    m.kind() == Kind::FnItem && crate::package::open_declaration(m, in_std)
                })
            })
}

/// Whether a module has a nested spec with an open item.
fn nested_open(world: &World, module: ModuleId) -> bool {
    world.module(module).children.values().any(|&child| {
        world.module(child).files.iter().any(|f| {
            world
                .spec_blocks
                .get(f)
                .is_some_and(|b| b.kind == BlockKind::Spec)
                && world
                    .file(*f)
                    .parsed
                    .tree
                    .root()
                    .children()
                    .any(|n| has_open(n, world.in_std(child)))
        }) || nested_open(world, child)
    })
}

#[test]
fn signature_lookup_agrees_with_the_whole_file_check() {
    let file = proverb_syntax::parse(
        "trait Counts {
            logic fn size(n: Nat) -> Nat;
            #[decreases(n)]
            logic fn value(n: Nat) -> Nat { if false { Self::size(n) } else { n } }
        }
        fn read(x: u32) -> u32 needs(@(x < 4)) { x }",
    );
    assert!(file.diags.is_empty(), "{:?}", file.diags);
    let tree = &file.tree;
    let mut exempt = bodies(tree, true);
    assert_eq!(exempt.len(), 2);
    exempt.extend(body_attributes(tree));
    assert_eq!(exempt.len(), 3);
    for name in tree.all().filter(|n| n.kind() == Kind::Ident) {
        assert_eq!(
            in_signature(tree, name.span()),
            !within(&exempt, name.span()),
            "name at {:?}",
            name.span()
        );
    }
}
