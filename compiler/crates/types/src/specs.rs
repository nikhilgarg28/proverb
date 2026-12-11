//! Module specs (RFC 0051) at the level of signatures.
//!
//! Resolution makes the pair one module: an open function or struct of the
//! spec is one item, the implementation's copy, with the spec's visibility.
//! Here the implementation's `impl` blocks that restate a declared `impl`
//! are folded into it, so the module has the one `impl` the spec declares,
//! and each copy is compared with the spec's declaration
//! (`mod.spec.restate`, `mod.spec.fields`). The spec's open declarations
//! stay among the signatures, marked `restated_by` their copy: their
//! signatures are compared, and they are neither checked as bodies nor
//! emitted.

use crate::codes;
use crate::items::{FnId, FnSig, ImplId, Reader, Sigs};
use crate::ty::{Kind, Store, Ty};
use proverb_resolve::{Def, FileId, ItemId, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Node, Source, Span};
use std::collections::HashMap;

/// Fold each restating `impl` block into the `impl` its spec declares, and
/// compare every copy with the spec's declaration. Returns whether the
/// `impl`s changed, so that their indexes are built again.
pub(crate) fn fold(sigs: &mut Sigs, resolved: &Resolved) -> bool {
    let world = &resolved.world;
    if world.spec_blocks.is_empty() {
        return false;
    }
    let reader = Reader::new(resolved);
    let mut diags = Vec::new();
    // the copy of each open function of a spec, by the spec's node
    let mut copies: HashMap<(FileId, u32), FnId> = HashMap::new();
    for (i, f) in sigs.fns.iter().enumerate() {
        if let Some(&spec) = world.completions.get(&(f.file, f.node)) {
            copies.insert(spec, FnId(i as u32));
        }
    }
    let mut pairs: Vec<(FnId, FnId)> = Vec::new();
    for i in 0..sigs.fns.len() {
        let f = &sigs.fns[i];
        if world.completed_in_spec(f.file, f.node)
            && let Some(&copy) = copies.get(&(f.file, f.node))
        {
            pairs.push((FnId(i as u32), copy));
        }
    }
    // restating blocks, each with the declared `impl`
    let at: HashMap<(FileId, u32), ImplId> = sigs
        .impls
        .iter()
        .enumerate()
        .map(|(i, imp)| ((imp.file, imp.node), ImplId(i as u32)))
        .collect();
    let mut removed = vec![false; sigs.impls.len()];
    let restating: Vec<(usize, ImplId, (FileId, u32))> = sigs
        .impls
        .iter()
        .enumerate()
        .filter_map(|(r, imp)| {
            let declared = world.restated_impl(imp.file, imp.node)?;
            Some((r, *at.get(&declared)?, declared))
        })
        .collect();
    for (r, d, declared) in restating {
        removed[r] = true;
        // The block restates open members only: the associated types (and
        // anything else) are the declared `impl`'s, written in the spec.
        let (file, node) = (sigs.impls[r].file, sigs.impls[r].node);
        let block = reader.tree(file).node(node);
        for extra in block
            .child(K::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|c| !c.is_token() && !matches!(c.kind(), K::FnItem | K::Attr))
        {
            let head = head_text(&reader, declared);
            let what = match extra.kind() {
                K::TypeItem => "an associated type",
                K::ConstItem => "a constant",
                _ => "an item",
            };
            diags.push((
                file,
                Diagnostic::new(
                    codes::SPEC_RESTATE,
                    format!("{what} is written again for the spec's `{head}`"),
                    extra.span(),
                    "written in the implementation",
                )
                .note("an `impl` block in the implementation restates only the members the declared `impl` leaves open; its associated types are written in the spec"),
            ));
        }
        let trait_impl = sigs.impls[r].interface.is_some();
        for m in std::mem::take(&mut sigs.impls[r].methods) {
            let name = sigs.fns[m.0 as usize].name.clone();
            let listed = sigs.impls[d.0 as usize]
                .methods
                .iter()
                .position(|&s| sigs.fns[s.0 as usize].name == name);
            let open = listed.filter(|&p| {
                let s = &sigs.fns[sigs.impls[d.0 as usize].methods[p].0 as usize];
                open_function(&reader, s)
            });
            match open {
                Some(p) => {
                    let spec = sigs.impls[d.0 as usize].methods[p];
                    sigs.impls[d.0 as usize].methods[p] = m;
                    pairs.push((spec, m));
                    let (vis, file) = {
                        let s = &sigs.fns[spec.0 as usize];
                        (s.vis, s.visibility_file)
                    };
                    let own = &mut sigs.fns[m.0 as usize];
                    own.vis = vis;
                    own.visibility_file = file;
                }
                // written again although the spec writes it whole:
                // resolution reports it (`mod.spec.final`)
                None if listed.is_some() => {}
                // A trait member the declared `impl` does not list uses the
                // trait's default; one it lists whole is written once, in
                // the spec (resolution reports that).
                None if trait_impl => {
                    let own = &sigs.fns[m.0 as usize];
                    let head = head_text(&reader, declared);
                    diags.push((
                        own.file,
                        Diagnostic::new(
                            codes::SPEC_RESTATE,
                            format!("`{name}` is not listed in the spec's `{head}`"),
                            own.name_span,
                            "supplied here",
                        )
                        .note("a trait member the declared `impl` does not list uses the trait's default; to supply it, list it in the spec's `impl`"),
                    ));
                    sigs.impls[d.0 as usize].methods.push(m);
                }
                // an inherent member the spec does not list is private to
                // the module (`mod.spec.private`)
                _ => sigs.impls[d.0 as usize].methods.push(m),
            }
            sigs.fns[m.0 as usize].owner = Some(d);
        }
    }
    for &(spec, copy) in &pairs {
        sigs.fns[spec.0 as usize].restated_by = Some(copy);
        sigs.fns[copy.0 as usize].restates = Some(spec);
    }
    sigs.diags.extend(diags);
    if !removed.contains(&true) {
        return false;
    }
    // number the `impl`s that remain again
    let mut renumber = Vec::with_capacity(removed.len());
    let mut next = 0u32;
    for &gone in &removed {
        renumber.push(ImplId(next));
        if !gone {
            next += 1;
        }
    }
    let kept: Vec<_> = std::mem::take(&mut sigs.impls)
        .into_iter()
        .zip(&removed)
        .filter(|(_, gone)| !**gone)
        .map(|(imp, _)| imp)
        .collect();
    sigs.impls = kept.into();
    for f in &mut sigs.fns {
        if let Some(owner) = f.owner {
            f.owner = Some(renumber[owner.0 as usize]);
        }
    }
    true
}

/// Compare each copy with the spec's declaration (`mod.spec.restate`,
/// `mod.spec.fields`), once the signatures are complete: the defaults of
/// generic parameters are lowered by then.
pub(crate) fn check(reader: &Reader<'_>, sigs: &mut Sigs) {
    if reader.unrecorded().world.spec_blocks.is_empty() {
        return;
    }
    let mut diags = Vec::new();
    for (i, f) in sigs.fns.iter().enumerate() {
        if let Some(spec) = f.restates
            && let Some(d) = Compare::new(reader, sigs, spec, FnId(i as u32)).run()
        {
            diags.push((f.file, d));
        }
    }
    fields(reader, sigs, &mut diags);
    private_impls(reader, sigs, &mut diags);
    incomplete_declarations(reader, sigs, &mut diags);
    sigs.diags.extend(diags);
}

/// The declarations that need a fact about the hidden fields of an open
/// struct whose module has no implementation (`mod.spec.complete`): a
/// struct or enum that holds one inline, whose finite size depends on them
/// (`types.decl.finite`); a constant or static of such a type, which must
/// be plain data (`const.item`); and `size_of` or `align_of` of one in a
/// constant's initializer, which this stage does not otherwise check.
fn incomplete_declarations(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    diags: &mut Vec<(FileId, Diagnostic)>,
) {
    let world = &reader.unrecorded().world;
    if !world
        .items
        .iter()
        .enumerate()
        .any(|(i, _)| world.incomplete_struct(ItemId(i as u32)).is_some())
    {
        return;
    }
    let mut adts: Vec<_> = sigs.adts.values().filter(|a| !a.logical).collect();
    adts.sort_by_key(|a| a.item.0);
    for a in adts {
        let fields = a
            .fields
            .iter()
            .filter(|f| !f.logical)
            .map(|f| (f.ty, f.span));
        let payloads = a
            .variants
            .iter()
            .flat_map(|v| v.payload.iter().map(move |&t| (t, v.span)));
        if let Some((id, at)) = fields
            .chain(payloads)
            .find_map(|(t, at)| Some((hidden_inline(world, sigs, &sigs.interner, t)?, at)))
        {
            diags.push((
                a.file,
                incomplete_use(
                    world,
                    id,
                    &format!("whether `{}` has a finite size", a.name),
                    at,
                ),
            ));
        }
    }
    let mut values: Vec<_> = sigs.values.iter().map(|(&id, &t)| (id, t)).collect();
    values.sort_by_key(|(id, _)| id.0);
    for (id, ty) in values {
        let item = world.item(id);
        if let Some(hidden) = hidden_inline(world, sigs, &sigs.interner, ty) {
            diags.push((
                item.file,
                incomplete_use(
                    world,
                    hidden,
                    &format!("whether the type of `{}` is plain data", item.name),
                    item.name_span,
                ),
            ));
            continue;
        }
        let decl = reader.tree(item.file).node(item.node);
        let Some(init) = decl.children().filter(|c| !c.is_token()).last() else {
            continue;
        };
        fn paths<'t>(n: Node<'t>, out: &mut Vec<Node<'t>>) {
            if n.kind() == K::PathExpr {
                out.push(n);
            }
            for c in n.children().filter(|c| !c.is_token()) {
                paths(c, out);
            }
        }
        let mut found = Vec::new();
        paths(init, &mut found);
        for path in found {
            let Some(seg) = path.children().filter(|c| c.kind() == K::PathSeg).last() else {
                continue;
            };
            let Some(name) = seg.child(K::Ident) else {
                continue;
            };
            if !matches!(
                crate::items::std_name(reader.def(item.file, name.index())),
                Some((
                    "size_of" | "align_of",
                    proverb_resolve::names::Standing::Function,
                    _
                ))
            ) {
                continue;
            }
            for arg in seg
                .child(K::GenericArgs)
                .into_iter()
                .flat_map(|g| g.children())
                .filter(|c| crate::items::is_type_node(c.kind()))
            {
                let t = crate::items::lower_in_file(reader, sigs, item.file, arg);
                if let Some(hidden) = hidden_inline(world, sigs, &sigs.interner, t) {
                    let text = arg.text(reader.text(item.file));
                    diags.push((
                        item.file,
                        incomplete_use(
                            world,
                            hidden,
                            &format!("the layout of `{text}`"),
                            arg.span(),
                        ),
                    ));
                }
            }
        }
    }
}

/// `mod.spec.private` for each `impl` block written inside an
/// implementation that no spec declares: whether the implementing type, with
/// transparent aliases replaced by their values, has as its outermost
/// constructor a type declared inside an implementation, then the rest of
/// the rule, read from the source.
fn private_impls(reader: &Reader<'_>, sigs: &Sigs, diags: &mut Vec<(FileId, Diagnostic)>) {
    let resolved = reader.unrecorded();
    let world = &resolved.world;
    let mut blocks = Vec::new();
    for imp in sigs.impls.iter() {
        if !resolved.inside_implementation(imp.file) {
            continue;
        }
        let head_inside = match sigs.interner.global_kind(imp.self_ty) {
            crate::ty::Kind::Adt(id, _) => {
                !world.spec_declarations.contains_key(&id)
                    && resolved.inside_implementation(world.item(id).file)
            }
            _ => false,
        };
        blocks.push((imp.file, imp.node, head_inside));
    }
    diags.extend(resolved.private_impls(&blocks));
}

/// Whether a function is declared without a body: an open function of a
/// spec.
fn open_function(reader: &Reader<'_>, f: &FnSig) -> bool {
    let decl = reader.tree(f.file).node(f.node);
    decl.kind() == K::FnItem && decl.child(K::Block).is_none()
}

/// An `impl` block's head, as written: `impl Area for Square`.
fn head_text(reader: &Reader<'_>, (file, node): (FileId, u32)) -> String {
    let n = reader.tree(file).node(node);
    let text = reader.text(file);
    let end = n
        .child(K::ItemList)
        .map_or(n.span().end, |l| l.span().start);
    text[n.span().start as usize..end as usize]
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

/// One open function of a spec against the implementation's copy
/// (`mod.spec.restate`): the same kind, generic parameters and bounds,
/// parameters and modes, result, and `needs` and `gives` entries, equal
/// after renaming. Types are compared as lowered, so a transparent alias
/// stands for its definition.
struct Compare<'a, 'r> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    spec: &'a FnSig,
    own: &'a FnSig,
    /// each name the copy declares, the spec's name it renames
    renamed: HashMap<u32, u32>,
}

impl<'a, 'r> Compare<'a, 'r> {
    fn new(reader: &'a Reader<'r>, sigs: &'a Sigs, spec: FnId, own: FnId) -> Self {
        Compare {
            reader,
            sigs,
            spec: &sigs.fns[spec.0 as usize],
            own: &sigs.fns[own.0 as usize],
            renamed: HashMap::new(),
        }
    }

    fn run(mut self) -> Option<Diagnostic> {
        let why = self.differs()?;
        let (own, spec) = (self.own, self.spec);
        let d = Diagnostic::new(
            codes::SPEC_RESTATE,
            format!("the signature of `{}` differs from the spec", own.name),
            own.name_span,
            "restated here",
        )
        .note(why)
        .note("the implementation writes an open function's signature as the spec does, up to the names of its parameters, results and generic parameters");
        Some(if spec.file == own.file {
            d.also(spec.name_span, "the spec's declaration")
        } else {
            let f = self.reader.unrecorded().world.file(spec.file);
            d.related(
                &Source::new(&f.path, &f.text),
                spec.name_span,
                "the spec's declaration",
            )
        })
    }

    fn differs(&mut self) -> Option<&'static str> {
        let (own, spec) = (self.own, self.spec);
        if own.logic != spec.logic {
            return Some("one is a logic function and the other is not");
        }
        // kinds and classes (`T: Copy`, `T: ?Discard`)
        let generic = |g: &crate::items::Generic| {
            (
                g.kind,
                g.copy,
                g.maybe_linear,
                g.logical,
                g.opaque_index,
                g.default.is_some(),
            )
        };
        if own.generics.len() != spec.generics.len()
            || own
                .generics
                .iter()
                .zip(&spec.generics)
                .any(|(a, b)| generic(a) != generic(b))
        {
            return Some("the generic parameters differ");
        }
        if own.bounds != spec.bounds || own.equalities != spec.equalities {
            return Some("the bounds differ");
        }
        if own.receiver.map(|r| r.0) != spec.receiver.map(|r| r.0)
            || own.written_receiver != spec.written_receiver
        {
            return Some("the receivers differ");
        }
        if own.params.len() != spec.params.len() {
            return Some("the number of parameters differs");
        }
        for (a, b) in own.params.iter().zip(&spec.params) {
            if a.mode != b.mode || a.ty != b.ty {
                return Some("a parameter's type or mode differs");
            }
        }
        if own.ret_mode != spec.ret_mode || own.ret != spec.ret {
            return Some("the results differ");
        }
        let own_decl = self.reader.tree(own.file).node(own.node);
        let spec_decl = self.reader.tree(spec.file).node(spec.node);
        // the names each declares, in order
        for kind in [K::Generics, K::Params, K::Ret] {
            match (own_decl.child(kind), spec_decl.child(kind)) {
                (Some(a), Some(b)) => self.binders(a, b),
                (None, None) => {}
                _ => return Some("the parameters or results differ"),
            }
        }
        // defaults: a type's as lowered, any other as resolved text
        for (a, b) in own.generics.iter().zip(&spec.generics) {
            let (Some(x), Some(y)) = (a.default, b.default) else {
                continue;
            };
            let same = match a.kind {
                crate::items::GenericKind::Type => {
                    let lowered = |f: &FnSig, g: &crate::items::Generic| {
                        self.sigs.defaults.get(&(f.file, g.decl)).copied()
                    };
                    lowered(own, a) == lowered(spec, b)
                }
                _ => {
                    let (tx, ty) = (
                        self.reader.tree(own.file).node(x),
                        self.reader.tree(spec.file).node(y),
                    );
                    self.same(
                        Side {
                            file: own.file,
                            node: tx,
                            env: None,
                        },
                        Side {
                            file: spec.file,
                            node: ty,
                            env: None,
                        },
                        K::GenericArgs,
                    )
                }
            };
            if !same {
                return Some("the defaults of the generic parameters differ");
            }
        }
        for (clause, why) in [
            (K::Needs, "the `needs` entries differ"),
            (K::Gives, "the `gives` entries differ"),
        ] {
            match (own_decl.child(clause), spec_decl.child(clause)) {
                (Some(a), Some(b))
                    if self.same(
                        Side {
                            file: own.file,
                            node: a,
                            env: None,
                        },
                        Side {
                            file: spec.file,
                            node: b,
                            env: None,
                        },
                        clause,
                    ) => {}
                (None, None) => {}
                _ => return Some(why),
            }
        }
        None
    }

    /// Pair the names two parts of the signatures declare, in order.
    fn binders(&mut self, a: Node<'_>, b: Node<'_>) {
        fn names(n: Node<'_>, out: &mut Vec<u32>) {
            for c in n.children() {
                if c.kind() == K::Ident && declares(n.kind()) {
                    out.push(c.index());
                } else if !c.is_token() {
                    names(c, out);
                }
            }
        }
        let (mut xs, mut ys) = (Vec::new(), Vec::new());
        names(a, &mut xs);
        names(b, &mut ys);
        for (x, y) in xs.into_iter().zip(ys) {
            self.renamed.insert(x, y);
        }
    }

    /// The same resolved text: the same tokens, each name referring to the
    /// same declaration or to the declarations the two rename. A written
    /// `unfold!` stands for the body it opens, one layer, at its arguments,
    /// and parentheses are not compared.
    fn same(&mut self, a: Side<'r>, b: Side<'r>, parent: K) -> bool {
        let (a, b) = (self.settle(a), self.settle(b));
        if a.node.kind() != b.node.kind() {
            // an `unfold!` on one side only: compare the body it opens
            return match (self.expand(&a), self.expand(&b)) {
                (Some(x), _) => self.same(x, b, parent),
                (None, Some(y)) => self.same(a, y, parent),
                (None, None) => false,
            };
        }
        if a.node.is_token() {
            let (ta, tb) = (
                a.node.text(self.reader.text(a.file)),
                b.node.text(self.reader.text(b.file)),
            );
            if a.node.kind() != K::Ident {
                return ta == tb;
            }
            return match (
                self.reader.def(a.file, a.node.index()),
                self.reader.def(b.file, b.node.index()),
            ) {
                (Some(Def::Local(x)), Some(Def::Local(y))) => {
                    x.kind == y.kind
                        && match (a.file == self.own.file && b.file == self.spec.file)
                            .then(|| self.renamed.get(&x.decl))
                            .flatten()
                        {
                            Some(&d) => d == y.decl,
                            None => ta == tb,
                        }
                }
                (Some(x), Some(y)) => x == y,
                (None, None) if declares(parent) => {
                    if a.file == self.own.file {
                        self.renamed.insert(a.node.index(), b.node.index());
                    }
                    true
                }
                (None, None) => ta == tb,
                _ => false,
            };
        }
        let children = |side: &Side<'r>| -> Vec<Side<'r>> {
            side.node
                .children()
                .map(|node| Side {
                    file: side.file,
                    node,
                    env: side.env.clone(),
                })
                .collect()
        };
        let (xs, ys) = (children(&a), children(&b));
        let kind = a.node.kind();
        if xs.len() == ys.len()
            && xs
                .iter()
                .zip(&ys)
                .all(|(x, y)| self.same(x.clone(), y.clone(), kind))
        {
            return true;
        }
        // the same `unfold!` on both sides that differ as written
        match (self.expand(&a), self.expand(&b)) {
            (Some(x), Some(y)) => self.same(x, y, parent),
            _ => false,
        }
    }

    /// The node a side stands for: inside a parenthesis, and a parameter of
    /// an opened body replaced by its argument.
    fn settle(&self, mut side: Side<'r>) -> Side<'r> {
        loop {
            let n = side.node;
            if n.kind() == K::ParenExpr
                && let Some(inner) = n.children().find(|c| !c.is_token())
            {
                side.node = inner;
                continue;
            }
            if n.kind() == K::PathExpr
                && let Some(env) = side.env.clone()
                && let [seg] = n.children().collect::<Vec<_>>().as_slice()
                && let Some(name) = seg.child(K::Ident)
                && seg.children().count() == 1
                && let Some(Def::Local(local)) = self.reader.def(side.file, name.index())
                && let Some(i) = env.params.iter().position(|&p| p == local.decl)
                && let Some(&arg) = env.args.get(i)
            {
                side = Side {
                    file: env.file,
                    node: arg,
                    env: None,
                };
                continue;
            }
            return side;
        }
    }

    /// The body a written `unfold!(f(args))` opens, one layer (RFC 0046),
    /// with its parameters standing for the arguments.
    fn expand(&self, side: &Side<'r>) -> Option<Side<'r>> {
        if side.node.kind() != K::UnfoldExpr || side.env.is_some() {
            return None;
        }
        let call = side.node.child(K::CallExpr)?;
        let callee = call.child(K::PathExpr)?;
        let name = callee
            .children()
            .filter(|c| c.kind() == K::PathSeg)
            .last()?
            .child(K::Ident)?;
        let Some(Def::Item(id)) = self.reader.def(side.file, name.index()) else {
            return None;
        };
        let item = self.reader.unrecorded().world.item(id);
        let decl = self.reader.tree(item.file).node(item.node);
        let body = decl.child(K::Block)?;
        let tail = body
            .children()
            .filter(|c| !c.is_token())
            .last()
            .filter(|c| c.kind() == K::ExprStmt && c.child(K::Semi).is_none())?
            .children()
            .find(|c| !c.is_token())?;
        let params = decl
            .child(K::Params)?
            .children()
            .filter(|p| p.kind() == K::Param)
            .filter_map(|p| p.child(K::Ident))
            .map(|i| i.index())
            .collect();
        let args = call
            .child(K::Args)?
            .children()
            .filter(|c| !c.is_token())
            .collect();
        Some(Side {
            file: item.file,
            node: tail,
            env: Some(std::rc::Rc::new(Env {
                params,
                args,
                file: side.file,
            })),
        })
    }
}

/// A node being compared, with the file it is in and, inside a body an
/// `unfold!` opened, the arguments its parameters stand for.
#[derive(Clone)]
struct Side<'r> {
    file: FileId,
    node: Node<'r>,
    env: Option<std::rc::Rc<Env<'r>>>,
}

/// The parameters of an opened body and the arguments of the `unfold!`,
/// written in `file`.
struct Env<'r> {
    params: Vec<u32>,
    args: Vec<Node<'r>>,
    file: FileId,
}

/// Whether a name token in a node of this kind declares a name: of a parameter, a generic
/// parameter, a named result or a pattern.
fn declares(parent: K) -> bool {
    matches!(
        parent,
        K::Param | K::GenericParam | K::ConstParam | K::IdentPat | K::BindPat | K::ClosureParam
    )
}

/// `mod.spec.fields`: each open struct's listed fields come first in the
/// implementation's copy, in the spec's order, with the same names and
/// types.
fn fields(reader: &Reader<'_>, sigs: &mut Sigs, diags: &mut Vec<(FileId, Diagnostic)>) {
    let world = &reader.unrecorded().world;
    let mut open: Vec<_> = world
        .spec_declarations
        .iter()
        .filter(|(id, _)| sigs.adts.contains_key(id))
        .map(|(&id, &at)| (id, at))
        .collect();
    open.sort_by_key(|(id, _)| id.0);
    for (id, (spec_file, spec_node)) in open {
        // classes and attributes are the spec's, checked against the whole
        // struct; the implementation does not write them again
        let item = world.item(id);
        let copy = reader.tree(item.file).node(item.node);
        if let Some(extra) = copy
            .children()
            .find(|c| matches!(c.kind(), K::Bounds | K::Attr))
        {
            diags.push((
                item.file,
                Diagnostic::new(
                    codes::SPEC_FIELDS,
                    format!("`{}` has its classes and attributes in the spec", item.name),
                    extra.span(),
                    "written in the implementation",
                )
                .note("the spec writes an open struct's classes and attributes, and they are checked against the whole struct"),
            ));
        }
        let declared = crate::items::spec_struct(reader, sigs, id, spec_file, spec_node);
        let adt = &sigs.adts[&id];
        let name = &adt.name;
        let related = |d: Diagnostic, at: Span, label: &str| {
            if spec_file == adt.file {
                d.also(at, label)
            } else {
                let f = world.file(spec_file);
                d.related(&Source::new(&f.path, &f.text), at, label)
            }
        };
        // the same generic parameters, classes, bounds and defaults
        let class =
            |g: &crate::items::Generic| (g.kind, g.copy, g.maybe_linear, g.logical, g.opaque_index);
        let header = if adt.generics.len() != declared.generics.len()
            || adt
                .generics
                .iter()
                .zip(&declared.generics)
                .any(|(a, b)| class(a) != class(b))
        {
            Some("the generic parameters differ")
        } else if adt.bounds != declared.bounds {
            Some("the bounds differ")
        } else if adt
            .generics
            .iter()
            .zip(&declared.defaults)
            .any(|(g, d)| match g.kind {
                crate::items::GenericKind::Type => {
                    sigs.defaults.get(&(adt.file, g.decl)).copied() != *d
                }
                _ => g.default.is_some() != d.is_some(),
            })
        {
            Some("the defaults of the generic parameters differ")
        } else {
            None
        };
        if let Some(why) = header {
            let spec_name = reader
                .tree(spec_file)
                .node(spec_node)
                .child(K::Ident)
                .map_or(world.item(id).name_span, |n| n.span());
            let d = Diagnostic::new(
                codes::SPEC_FIELDS,
                format!("the declaration of `{name}` differs from the spec"),
                world.item(id).name_span,
                "in the implementation",
            )
            .note(why)
            .note("the implementation writes an open struct with the generic parameters, bounds and where-clauses the spec writes");
            diags.push((adt.file, related(d, spec_name, "the spec's declaration")));
            continue;
        }
        for (i, (field, ty, span)) in declared.fields.into_iter().enumerate() {
            let why = match adt.fields.iter().position(|f| f.name == field) {
                None => Some((
                    format!("`{name}` has no field `{field}`"),
                    "the implementation's struct writes every field the spec lists",
                )),
                Some(p) if p != i => Some((
                    format!("field `{field}` of `{name}` differs from the spec"),
                    "the fields the spec lists come first, in the spec's order",
                )),
                Some(p) if adt.fields[p].ty != ty => Some((
                    format!("field `{field}` of `{name}` differs from the spec"),
                    "a listed field has the type the spec writes",
                )),
                _ => None,
            };
            if let Some((message, note)) = why {
                let own_at = adt
                    .fields
                    .iter()
                    .find(|f| f.name == field)
                    .map_or(world.item(id).name_span, |f| f.span);
                let d =
                    Diagnostic::new(codes::SPEC_FIELDS, message, own_at, "in the implementation")
                        .note(note);
                diags.push((adt.file, related(d, span, "listed in the spec")));
                break;
            }
        }
    }
}

/// The open struct of an incomplete module that a type holds inline, if
/// any: the type's layout, and every other fact that depends on the
/// struct's hidden fields, is not known (`mod.spec.complete`,
/// `mod.spec.fields`). A pointer or reference holds nothing inline.
pub(crate) fn hidden_inline(
    world: &proverb_resolve::World,
    sigs: &Sigs,
    store: &impl Store,
    ty: Ty,
) -> Option<ItemId> {
    if world.spec_blocks.is_empty() {
        return None;
    }
    let mut seen = Vec::new();
    hidden_in(world, sigs, store, ty, &mut seen)
}

fn hidden_in(
    world: &proverb_resolve::World,
    sigs: &Sigs,
    store: &impl Store,
    ty: Ty,
    seen: &mut Vec<ItemId>,
) -> Option<ItemId> {
    match store.kind(ty) {
        Kind::Tuple(l) => {
            (0..store.len(l)).find_map(|i| hidden_in(world, sigs, store, store.at(l, i), seen))
        }
        Kind::Array(e, _) => hidden_in(world, sigs, store, e, seen),
        Kind::Adt(id, l) => {
            if world.incomplete_struct(id).is_some() {
                return Some(id);
            }
            if seen.contains(&id) {
                return None;
            }
            seen.push(id);
            let a = sigs.adts.get(&id)?;
            // the arguments it holds inline are among its fields' types,
            // or are given here
            let parts = a
                .fields
                .iter()
                .filter(|f| !f.logical)
                .map(|f| f.ty)
                .chain(a.variants.iter().flat_map(|v| v.payload.iter().copied()));
            for t in parts {
                if let Some(h) = hidden_in(world, sigs, store, t, seen) {
                    return Some(h);
                }
            }
            (0..store.len(l)).find_map(|i| hidden_in(world, sigs, store, store.at(l, i), seen))
        }
        _ => None,
    }
}

/// The error for a use that needs a fact about a struct's hidden fields
/// while its module has no implementation.
pub(crate) fn incomplete_use(
    world: &proverb_resolve::World,
    id: ItemId,
    fact: &str,
    at: Span,
) -> Diagnostic {
    let module = world
        .incomplete_struct(id)
        .and_then(|m| world.module(m).path.last().cloned())
        .unwrap_or_default();
    Diagnostic::new(
        codes::SPEC_INCOMPLETE,
        format!("{fact} is not known: `{module}` has no implementation"),
        at,
        format!(
            "`{}` has fields its spec does not list",
            world.item(id).name
        ),
    )
    .note("the fields a spec does not list are written by the module's implementation; what depends on them is known once it is written")
}
