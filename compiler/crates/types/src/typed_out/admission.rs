//! Source declarations that cannot be represented by a bodyless Core
//! signature. Check these before export, while the declaration sites,
//! selected callees and source spans are still available.
use super::*;
use crate::constants::{NoValue, Spot, circle, declared_value};
use proverb_resolve::World;
use proverb_syntax::{
    Code, Diagnostic, Span, Tree,
    hash::{FastMap, FastSet},
};
use std::collections::hash_map::Entry;

/// Where a declaration stands.
type Site = (FileId, u32);

pub fn declaration_errors(
    resolved: &Resolved,
    checked: &crate::Checked,
) -> Vec<(FileId, Diagnostic)> {
    let mut imports = Imports::default();
    imports.update(&resolved.world);
    let untrusted = imports.untrusted().collect();
    Declarations {
        resolved,
        checked,
        imports: &imports,
    }
    .all_errors(&untrusted)
}

/// The functions that the files beside the standard library import.
#[derive(Default)]
struct Imports(Vec<FileImports>);

struct FileImports {
    tree: Tree,
    /// by the node of each, whether it says why it is trusted
    trusted: FastMap<u32, bool>,
}

impl Imports {
    /// Read the files that are other ones now.
    fn update(&mut self, world: &World) {
        self.0.truncate(world.files.len());
        for (i, file) in world.files.iter().enumerate() {
            let tree = &file.parsed.tree;
            let same = |last: &FileImports| last.tree.shares_nodes(tree);
            if self.0.get(i).is_some_and(same) {
                continue;
            }
            let row = FileImports {
                tree: tree.clone(),
                trusted: Self::read(world, FileId(i as u32)),
            };
            match self.0.get_mut(i) {
                Some(last) => *last = row,
                None => self.0.push(row),
            }
        }
    }

    fn read(world: &World, file: FileId) -> FastMap<u32, bool> {
        if world.beside_std(file) {
            return FastMap::default();
        }
        let root = world.file(file).parsed.tree.root();
        let blocks = root.children().filter(|n| n.kind() == K::ForeignBlock);
        let items = blocks.filter_map(|header| header.child(K::ItemList));
        let functions = items.flat_map(|items| items.children());
        functions
            .filter(|n| n.kind() == K::FnItem)
            .map(|n| (n.index(), n.child(K::TrustedNote).is_some()))
            .collect()
    }

    fn of(&self, (file, node): Site) -> Option<bool> {
        self.0[file.0 as usize].trusted.get(&node).copied()
    }

    fn untrusted(&self) -> impl Iterator<Item = Site> {
        self.0.iter().enumerate().flat_map(|(i, file)| {
            let nodes = file.trusted.iter().filter(|(_, trusted)| !**trusted);
            nodes.map(move |(&node, _)| (FileId(i as u32), node))
        })
    }
}

struct Declarations<'a> {
    resolved: &'a Resolved,
    checked: &'a crate::Checked,
    imports: &'a Imports,
}

impl<'a> Declarations<'a> {
    fn all_errors(&self, untrusted: &FastSet<Site>) -> Vec<(FileId, Diagnostic)> {
        let sigs = &self.checked.sigs;
        let first = if self.resolved.world.client_package().is_some() {
            sigs.done_fns
        } else {
            0
        };
        self.errors(untrusted, true, || sigs.fns.indexed_from(first))
    }

    /// The errors in these functions, and in the initializers if asked to.
    fn errors<I: Iterator<Item = (usize, &'a FnSig)>>(
        &self,
        untrusted: &FastSet<Site>,
        values: bool,
        functions: impl Fn() -> I,
    ) -> Vec<(FileId, Diagnostic)> {
        let mut errors: Vec<_> = functions()
            .filter_map(|(_, f)| self.without_body(f))
            .collect();
        if !untrusted.is_empty() {
            self.untrusted_calls(untrusted, functions(), &mut errors);
        }
        if values {
            self.initializers(&mut errors);
        }
        errors.sort_by_key(|(file, d)| (file.0, d.primary.span.start));
        // what is wrong in one constant is found again by each that names it
        errors.dedup_by(|(file, d), (other, first)| {
            file == other && d.code == first.code && d.primary.span == first.primary.span
        });
        errors
    }

    fn without_body(&self, f: &FnSig) -> Option<(FileId, Diagnostic)> {
        let world = &self.resolved.world;
        if world.beside_std(f.file) || f.restated_by.is_some() || f.trait_owner.is_some() {
            return None;
        }
        if self.imports.of((f.file, f.node)).is_some() {
            return None;
        }
        let n = world.file(f.file).parsed.tree.node(f.node);
        let error = match n.child(K::Block) {
            // a logical constant's body is its initializer (`const.logical`)
            None if !world.is_spec_block(f.file)
                && n.kind() != K::ConstItem
                && n.constant_named().is_none() =>
            {
                Diagnostic::new(
                    Code(115),
                    "a function declaration needs an implementation",
                    f.name_span,
                    "a signature alone cannot establish its contract",
                )
            }
            Some(block) if crate::check::elided(block) => Diagnostic::new(
                Code(111),
                "a body to come is allowed only in the standard library",
                block.span(),
                "write the body",
            ),
            _ => return None,
        };
        Some((f.file, error))
    }

    /// The calls of imports without a reason to trust them.
    fn untrusted_calls(
        &self,
        untrusted: &FastSet<Site>,
        functions: impl Iterator<Item = (usize, &'a FnSig)>,
        errors: &mut Vec<(FileId, Diagnostic)>,
    ) {
        let (world, checked) = (&self.resolved.world, self.checked);
        // The missing reason belongs to the declaration. Preserve the
        // evidence from every call, including on typed replay. Body maps
        // need not enumerate call sites in source order.
        let mut uses = std::collections::BTreeMap::<u32, Vec<_>>::new();
        for (i, f) in functions {
            if world.beside_std(f.file) {
                continue;
            }
            let mut check = |at, function: FnId| {
                let callee = checked.sigs.fns.original(function.0 as usize);
                if callee.is_some_and(|f| untrusted.contains(&(f.file, f.node))) {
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

    fn initializers(&self, errors: &mut Vec<(FileId, Diagnostic)>) {
        let (resolved, checked) = (self.resolved, self.checked);
        let world = &resolved.world;
        // Validate even unused initializers. Constants are substituted at
        // uses. An immutable static gets a declaration and keeps its place.
        // A logical constant is checked as the logic fn it is
        // (`const.logical`), and has nothing to emit.
        let logical =
            |f: Option<crate::FnId>| f.is_some_and(|f| checked.sigs.fns[f.0 as usize].logic);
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
        // the values that traits have for their constants (`const.trait`)
        let mut defaults: Vec<_> = (sigs.traits.values())
            .filter(|t| !world.beside_std(t.file))
            .flat_map(|t| t.constants.iter().filter_map(|c| c.default))
            .map(|f| &sigs.fns[f.0 as usize])
            .collect();
        defaults.sort_by_key(|f| (f.file, f.node));
        if values.peek().is_some() || associated.peek().is_some() || !defaults.is_empty() {
            let foreign = crate::foreign::Values::new(crate::Reader::new(resolved), sigs);
            let cx = crate::body_context(crate::Reader::new(resolved), sigs, &foreign, false);
            // the circles that a constant or static is in, each once
            let mut circles: Vec<Vec<Spot>> = Vec::new();
            let mut settle = |spot, file, name, diagnostics: Vec<(FileId, Diagnostic)>, value| {
                match value {
                    // one that only leads to a circle has no error of its own
                    Err(NoValue::Circle(path)) => {
                        if path.contains(&spot) && !circles.iter().any(|c| c.contains(&spot)) {
                            errors.extend(circle(&cx.reader, &path));
                            circles.push(path);
                        }
                    }
                    Err(why) if diagnostics.iter().all(|(_, d)| d.is_warning()) => {
                        errors.push(no_value(file, name, why));
                    }
                    _ => {}
                }
                errors.extend(diagnostics.into_iter().filter(|(_, d)| !d.is_warning()));
            };
            // the statics that each one leads to
            let mut leads = FastMap::default();
            for (&id, _) in values {
                let item = world.item(id);
                let value = declared_value(&cx.reader, sigs, Spot::Item(id));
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
                settle(
                    Spot::Item(id),
                    item.file,
                    item.name_span,
                    found,
                    value.map(drop),
                );
            }
            let mut led: Vec<_> = (leads.keys().copied())
                .filter_map(|id| leads_back(&leads, id))
                .collect();
            // each circle once, from the static in it that is declared first
            led.retain(|path| path.iter().min() == path.first());
            led.sort();
            for (id, k) in associated {
                let imp = &sigs.impls[id.0 as usize];
                let decl = cx.reader.node(imp.file, imp.consts[k].node);
                let name = decl
                    .child(proverb_syntax::Kind::Ident)
                    .map_or(decl.span(), |n| n.span());
                let spot = Spot::associated(imp, k);
                let value = match declared_value(&cx.reader, sigs, spot) {
                    // its value depends on parameters, or on a trait's
                    // constant: what is proved and emitted is the function
                    // of its value (`const.impl`, `const.trait`)
                    Err(NoValue::Unsupported)
                        if (imp.constants.iter())
                            .any(|c| c.iter().any(|f| Some(f) == imp.consts[k].function)) =>
                    {
                        crate::constants::is_expression(&cx.reader, sigs, imp.file, decl)
                    }
                    value => value.map(drop),
                };
                let found = crate::check::check_associated_constant(&cx, id, k);
                settle(spot, imp.file, name, found, value);
            }
            for f in &defaults {
                let decl = cx.reader.node(f.file, f.node);
                let decl = decl.constant_named().unwrap_or(decl);
                if let Err(why) =
                    crate::constants::is_expression(&cx.reader, sigs, f.file, decl)
                {
                    errors.push(no_value(f.file, f.name_span, why));
                }
            }
            errors.extend(led.iter().filter_map(|path| {
                let path: Vec<_> = path.iter().map(|&id| Spot::Item(id)).collect();
                circle(&cx.reader, &path)
            }));
        }
    }
}

/// Validates each revision of a live target. It goes on from the last one
/// without errors, so that an edit costs only what it reaches, also while
/// the program has an error.
#[derive(Default)]
pub struct DeclarationSession {
    imports: Imports,
    last: Option<Clean>,
}

/// A revision without errors.
struct Clean {
    version: crate::ExportVersion,
    untrusted: FastSet<Site>,
}

impl DeclarationSession {
    /// The errors, and whether most of the program did not have to be read.
    pub fn check(
        &mut self,
        resolved: &Resolved,
        checked: &crate::Checked,
    ) -> (Vec<(FileId, Diagnostic)>, bool) {
        self.imports.update(&resolved.world);
        let untrusted: FastSet<_> = self.imports.untrusted().collect();
        let declarations = Declarations {
            resolved,
            checked,
            imports: &self.imports,
        };
        let last = (self.last.as_ref())
            // Any function can call an import that lost its reason.
            .filter(|last| untrusted.is_subset(&last.untrusted))
            .and_then(|last| Some((last, checked.edited_functions(resolved, &last.version)?)));
        let sparse = last.is_some();
        let errors = match last {
            Some((last, edited)) => {
                // An initializer reads declarations, not bodies.
                let values = !checked.follows(&last.version);
                let sigs = &checked.sigs;
                let edited = || (edited.iter()).filter_map(|&i| Some((i, sigs.fns.get(i)?)));
                declarations.errors(&untrusted, values, edited)
            }
            None => declarations.all_errors(&untrusted),
        };
        if errors.is_empty() {
            let version = checked.export_version();
            self.last = Some(Clean { version, untrusted });
        }
        (errors, sparse)
    }
}

/// The way on which handles lead from the static `id` back to it, a
/// shortest one (`const.eval.order`).
fn leads_back(leads: &FastMap<ItemId, Vec<ItemId>>, id: ItemId) -> Option<Vec<ItemId>> {
    // the static that each one was first reached from
    let mut from = FastMap::default();
    let mut todo = std::collections::VecDeque::from([id]);
    while let Some(at) = todo.pop_front() {
        for &to in leads.get(&at).into_iter().flatten() {
            if to == id {
                let mut path = vec![at];
                while let Some(&before) = path.last().and_then(|last| from.get(last)) {
                    path.push(before);
                }
                path.reverse();
                return Some(path);
            }
            if let Entry::Vacant(new) = from.entry(to) {
                new.insert(at);
                todo.push_back(to);
            }
        }
    }
    None
}

/// Why the constant or static named at `name` has no value.
fn no_value(file: FileId, name: Span, why: NoValue) -> (FileId, Diagnostic) {
    match why {
        NoValue::NotConstant(file, d) | NoValue::Stops(file, d) => (file, *d),
        NoValue::NoHandle(file, at) => (file, crate::constants::no_handle(at)),
        NoValue::Circle(_) | NoValue::Unsupported => (
            file,
            Diagnostic::new(
                Code(300),
                "the compiler cannot yet emit this initializer",
                name,
                format!("only {} are supported", crate::constants::MADE_OF),
            ),
        ),
    }
}
