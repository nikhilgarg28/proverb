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
use proverb_resolve::{Def, FileId, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Node, Source};
use std::collections::HashMap;

/// Fold each restating `impl` block into the `impl` its spec declares, and
/// compare every copy with the spec's declaration. Returns whether the
/// `impl`s changed, so that their indexes are built again.
pub(crate) fn fold(sigs: &mut Sigs, resolved: &Resolved) -> bool {
    let world = &resolved.world;
    if world.spec_blocks.is_empty() {
        return false;
    }
    let reader = Reader { resolved };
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
                // A trait member the declared `impl` does not list uses the
                // trait's default; one it lists whole is written once, in
                // the spec (resolution reports that).
                None if trait_impl && listed.is_none() => {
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
        if let Some(d) = Compare::new(&reader, sigs, spec, copy).run() {
            diags.push((sigs.fns[copy.0 as usize].file, d));
        }
    }
    fields(&reader, sigs, &mut diags);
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
    let mut i = 0;
    sigs.impls.retain(|_| {
        i += 1;
        !removed[i - 1]
    });
    for f in &mut sigs.fns {
        if let Some(owner) = f.owner {
            f.owner = Some(renumber[owner.0 as usize]);
        }
    }
    true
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
    spec: &'a FnSig,
    own: &'a FnSig,
    /// each name the copy declares, the spec's name it renames
    renamed: HashMap<u32, u32>,
}

impl<'a, 'r> Compare<'a, 'r> {
    fn new(reader: &'a Reader<'r>, sigs: &'a Sigs, spec: FnId, own: FnId) -> Self {
        Compare {
            reader,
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
            let f = self.reader.resolved.world.file(spec.file);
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
        let kinds = |f: &FnSig| f.generics.iter().map(|g| g.kind).collect::<Vec<_>>();
        if kinds(own) != kinds(spec) {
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
        for (clause, why) in [
            (K::Needs, "the `needs` entries differ"),
            (K::Gives, "the `gives` entries differ"),
        ] {
            match (own_decl.child(clause), spec_decl.child(clause)) {
                (Some(a), Some(b)) if self.same(a, b, clause) => {}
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
    /// same declaration or to the declarations the two rename.
    fn same(&mut self, a: Node<'_>, b: Node<'_>, parent: K) -> bool {
        if a.kind() != b.kind() {
            return false;
        }
        let (fa, fb) = (self.own.file, self.spec.file);
        if a.is_token() {
            let (ta, tb) = (a.text(self.reader.text(fa)), b.text(self.reader.text(fb)));
            if a.kind() != K::Ident {
                return ta == tb;
            }
            return match (
                self.reader.def(fa, a.index()),
                self.reader.def(fb, b.index()),
            ) {
                (Some(Def::Local(x)), Some(Def::Local(y))) => {
                    x.kind == y.kind
                        && match self.renamed.get(&x.decl) {
                            Some(&d) => d == y.decl,
                            None => ta == tb,
                        }
                }
                (Some(x), Some(y)) => x == y,
                (None, None) if declares(parent) => {
                    self.renamed.insert(a.index(), b.index());
                    true
                }
                (None, None) => ta == tb,
                _ => false,
            };
        }
        // types inside the contracts are compared as written
        let (xs, ys): (Vec<_>, Vec<_>) = (a.children().collect(), b.children().collect());
        xs.len() == ys.len()
            && xs
                .into_iter()
                .zip(ys)
                .all(|(x, y)| self.same(x, y, a.kind()))
    }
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
    let world = &reader.resolved.world;
    let mut open: Vec<_> = world
        .spec_declarations
        .iter()
        .filter(|(id, _)| sigs.adts.contains_key(id))
        .map(|(&id, &at)| (id, at))
        .collect();
    open.sort_by_key(|(id, _)| id.0);
    for (id, (spec_file, spec_node)) in open {
        let listed = crate::items::listed_fields(reader, sigs, id, spec_file, spec_node);
        let adt = &sigs.adts[&id];
        let name = &adt.name;
        for (i, (field, ty, span)) in listed.into_iter().enumerate() {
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
                let f = world.file(spec_file);
                let mut d =
                    Diagnostic::new(codes::SPEC_FIELDS, message, own_at, "in the implementation")
                        .note(note);
                d = if spec_file == adt.file {
                    d.also(span, "listed in the spec")
                } else {
                    d.related(&Source::new(&f.path, &f.text), span, "listed in the spec")
                };
                diags.push((adt.file, d));
                break;
            }
        }
    }
}
