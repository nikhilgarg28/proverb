//! Termination of implementations by their form (RFC 0044): an
//! implementation's bounds and the projections its associated types name
//! are below its head (`core.check.impl.founded`,
//! `core.check.impl.founded.assoc`), and the traits a trait requires never
//! lead back to it (`core.check.trait.acyclic`). These checks are all the
//! search for implementations needs to end; no other analysis runs.

use crate::codes;
use crate::items::{Generic, GenericKind, ImplSig, Reader, Sigs, TraitApplication};
use crate::ty::{Kind, Store, Ty};
use proverb_resolve::{Def, FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K, Span};
use std::collections::HashSet;

/// A type's size and how often each type parameter occurs in it.
#[derive(Clone, Default)]
struct Measure {
    size: usize,
    occurs: Vec<usize>,
}

impl Measure {
    fn add(&mut self, other: &Measure) {
        self.size += other.size;
        if self.occurs.len() < other.occurs.len() {
            self.occurs.resize(other.occurs.len(), 0);
        }
        for (i, n) in other.occurs.iter().enumerate() {
            self.occurs[i] += n;
        }
    }

    fn occurs(&self, i: usize) -> usize {
        self.occurs.get(i).copied().unwrap_or(0)
    }

    /// No parameter occurs here more often than in `other`: the first
    /// that does, if any.
    fn more_often(&self, other: &Measure) -> Option<usize> {
        (0..self.occurs.len()).find(|&i| self.occurs(i) > other.occurs(i))
    }

    fn smaller(&self, other: &Measure) -> bool {
        self.size < other.size && self.more_often(other).is_none()
    }

    fn not_larger(&self, other: &Measure) -> bool {
        self.size <= other.size && self.more_often(other).is_none()
    }
}

/// The size of a type: the names and type parameters written in it, each
/// occurrence counted; logical arguments count nothing.
fn measure(store: &impl Store, generics: &[Generic], t: Ty) -> Measure {
    let mut m = Measure::default();
    let list = |m: &mut Measure, l| {
        for i in 0..store.len(l) {
            m.add(&measure(store, generics, store.at(l, i)));
        }
    };
    match store.kind(t) {
        Kind::Param(i) => {
            if generics
                .get(i as usize)
                .is_none_or(|g| g.kind == GenericKind::Type)
            {
                m.size = 1;
                m.occurs = vec![0; i as usize + 1];
                m.occurs[i as usize] = 1;
            }
        }
        Kind::ScopedIndex(..) | Kind::LocalIndex(..) => {}
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l) => {
            m.size = 1;
            list(&mut m, l);
        }
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) => {
            m.size = 1;
            m.add(&measure(store, generics, e));
        }
        // a function pointer counts as a name (RFC 0044)
        Kind::FnPtr(l, r, _) => {
            m.size = 1;
            list(&mut m, l);
            m.add(&measure(store, generics, r));
        }
        Kind::Arrow(a, b) => {
            m.size = 1;
            m.add(&measure(store, generics, a));
            m.add(&measure(store, generics, b));
        }
        _ => m.size = 1,
    }
    m
}

fn measure_all(store: &impl Store, generics: &[Generic], ts: &[Ty]) -> Measure {
    let mut m = Measure::default();
    for &t in ts {
        m.add(&measure(store, generics, t));
    }
    m
}

/// Whether a type names an associated type.
pub(crate) fn names_associated(store: &impl Store, t: Ty) -> bool {
    let list = |l| (0..store.len(l)).any(|i| names_associated(store, store.at(l, i)));
    match store.kind(t) {
        Kind::Associated(..) => true,
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => list(l),
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) => names_associated(store, e),
        Kind::Arrow(a, b) => names_associated(store, a) || names_associated(store, b),
        Kind::FnPtr(l, r, _) => list(l) || names_associated(store, r),
        _ => false,
    }
}

/// Why a goal `X, B..` is not below a head `H, A..`, if it is not: the
/// receiver is smaller, or no larger with the whole goal smaller.
enum NotBelow {
    /// a parameter occurs in the goal more often than in the head
    MoreOften(usize),
    Size,
}

fn below(
    store: &impl Store,
    generics: &[Generic],
    goal: &[Ty],
    head: &[Ty],
) -> Result<(), NotBelow> {
    let (x, h) = (
        measure(store, generics, goal[0]),
        measure(store, generics, head[0]),
    );
    if x.smaller(&h) {
        return Ok(());
    }
    let (whole, whole_head) = (
        measure_all(store, generics, goal),
        measure_all(store, generics, head),
    );
    if x.not_larger(&h) && whole.smaller(&whole_head) {
        return Ok(());
    }
    match whole.more_often(&whole_head).or(x.more_often(&h)) {
        Some(i) => Err(NotBelow::MoreOften(i)),
        None => Err(NotBelow::Size),
    }
}

/// The span of an implementation's header, from `impl` to its body.
pub(super) fn header(reader: &Reader<'_>, file: FileId, node: u32) -> Span {
    let decl = reader.node(file, node);
    let span = decl.span();
    match decl.child(K::ItemList) {
        Some(body) => Span::new(span.start, body.span().start.max(span.start)),
        None => span,
    }
}

fn show(reader: &Reader<'_>, sigs: &Sigs, generics: &[Generic], t: Ty) -> String {
    crate::show_in(reader, &sigs.interner, generics, t)
}

fn show_goal(
    reader: &Reader<'_>,
    sigs: &Sigs,
    generics: &[Generic],
    b: &TraitApplication,
) -> String {
    show_goal_in(reader, &sigs.interner, generics, b)
}

fn show_goal_in(
    reader: &Reader<'_>,
    store: &impl Store,
    generics: &[Generic],
    b: &TraitApplication,
) -> String {
    let show = |t| crate::show_in(reader, store, generics, t);
    let name = &reader.resolved().world.item(b.interface).name;
    let args: Vec<String> = b.arguments.iter().map(|t| show(*t)).collect();
    let bound = if args.is_empty() {
        name.clone()
    } else {
        format!("{name}<{}>", args.join(", "))
    };
    format!("{}: {bound}", show(b.receiver))
}

fn params(store: &impl Store, generics: &[Generic], ts: &[Ty]) -> Vec<usize> {
    let m = measure_all(store, generics, ts);
    (0..m.occurs.len()).filter(|&i| m.occurs(i) > 0).collect()
}

/// A conservative proof by construction for a relation's laws, the same
/// for a written relation and a derived one. Equality pulled back along
/// the same projection on each operand is reflexive. Intersections
/// preserve symmetry, transitivity and reflexivity. A component compared
/// with its own `==` keeps symmetry and transitivity, and is reflexive
/// when the component's relation is an equivalence.
#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
enum Law {
    Partial,
    Reflexive,
}

/// A component an atom compares with its own `==`.
#[derive(Clone, PartialEq, Eq)]
enum Part {
    Field(String),
    /// the variant, by name, and the payload position
    Payload(String, usize),
}

/// The laws a relation's body establishes by its form, and the
/// components whose `==` must be reflexive for the reflexive law.
struct Shape {
    law: Law,
    parts: Vec<Part>,
}

impl Shape {
    fn and(mut self, other: Shape) -> Shape {
        self.law = self.law.min(other.law);
        for p in other.parts {
            if !self.parts.contains(&p) {
                self.parts.push(p);
            }
        }
        self
    }

    fn just(law: Law) -> Shape {
        Shape { law, parts: vec![] }
    }
}

/// The operands of the relation, and inside a match on both, the payloads
/// of the variant the arm is for.
struct Sides<'s> {
    text: &'s str,
    a: &'s str,
    b: &'s str,
    payload: Option<(&'s str, Vec<&'s str>, Vec<&'s str>)>,
}

fn relation_shape(reader: &Reader<'_>, sigs: &Sigs, imp: &ImplSig) -> Option<Shape> {
    let f = &sigs.fns[imp.methods.first()?.0 as usize];
    let [a, b] = f.params.as_slice() else {
        return None;
    };
    let file = reader.resolved().world.file(f.file);
    let block = file.parsed.tree.node(f.node).child(K::Block)?;
    let mut stmts = block.children().filter(|n| !n.is_token());
    let stmt = stmts.next()?;
    if stmts.next().is_some() || stmt.kind() != K::ExprStmt {
        return None;
    }
    let sides = Sides {
        text: &file.text,
        a: &a.name,
        b: &b.name,
        payload: None,
    };
    classify(stmt.children().find(|n| !n.is_token())?, &sides)
}

fn operands(expr: proverb_syntax::Node<'_>) -> Vec<proverb_syntax::Node<'_>> {
    expr.children().filter(|n| !n.is_token()).collect()
}

fn classify<'t>(expr: proverb_syntax::Node<'t>, sides: &Sides<'t>) -> Option<Shape> {
    let text = sides.text;
    match expr.kind() {
        K::Lit => {
            return match expr.text(text) {
                "true" => Some(Shape::just(Law::Reflexive)),
                "false" => Some(Shape::just(Law::Partial)),
                _ => None,
            };
        }
        K::MatchExpr => return classify_match(expr, sides),
        K::BinExpr => {}
        _ => return None,
    }
    let [l, r] = operands(expr)[..] else {
        return None;
    };
    if expr.children().filter(|c| c.kind() == K::Amp).count() == 2 {
        return Some(classify(l, sides)?.and(classify(r, sides)?));
    }
    let same = expr.child(K::EqEqEq).is_some();
    if !same && expr.child(K::EqEq).is_none() {
        return None;
    }
    if l.kind() == K::Lit && r.kind() == K::Lit {
        return Some(Shape::just(if same && l.text(text) == r.text(text) {
            Law::Reflexive
        } else {
            Law::Partial
        }));
    }
    let pair = |x: &str, y: &str, a: &str, b: &str| (x == a && y == b) || (x == b && y == a);
    let compared = |part: Part| Shape {
        law: Law::Reflexive,
        parts: if same { vec![] } else { vec![part] },
    };
    if same && pair(l.text(text), r.text(text), sides.a, sides.b) {
        return Some(Shape::just(Law::Reflexive));
    }
    if l.kind() == K::FieldExpr && r.kind() == K::FieldExpr {
        fn key<'t>(n: proverb_syntax::Node<'t>, text: &'t str) -> Option<&'t str> {
            n.children()
                .filter(|c| matches!(c.kind(), K::Ident | K::Int))
                .last()
                .map(|c| c.text(text))
        }
        let (lb, rb) = (l.child(K::PathExpr)?, r.child(K::PathExpr)?);
        let field = key(l, text)?;
        if pair(lb.text(text), rb.text(text), sides.a, sides.b) && Some(field) == key(r, text) {
            return Some(compared(Part::Field(field.to_owned())));
        }
        return None;
    }
    if let Some((variant, xs, ys)) = &sides.payload
        && l.kind() == K::PathExpr
        && r.kind() == K::PathExpr
    {
        let (x, y) = (l.text(text), r.text(text));
        let i = xs.iter().position(|n| *n == x || *n == y)?;
        if pair(x, y, xs[i], ys.get(i)?) {
            return Some(compared(Part::Payload((*variant).to_owned(), i)));
        }
    }
    None
}

/// A variant pattern whose payloads are all bound by distinct plain names:
/// its path as written, its variant's name, and the names.
fn variant_pattern<'t>(
    pat: proverb_syntax::Node<'t>,
    text: &'t str,
) -> Option<(&'t str, &'t str, Vec<&'t str>)> {
    if !matches!(pat.kind(), K::TupleStructPat | K::PathPat) {
        return None;
    }
    let path: Vec<_> = pat
        .children()
        .take_while(|c| c.kind() != K::LParen)
        .collect();
    let (first, last) = (path.first()?, path.last()?);
    if last.kind() != K::Ident {
        return None;
    }
    let mut names = Vec::new();
    for c in pat.children().skip(path.len()) {
        match c.kind() {
            K::IdentPat
                if c.children().filter(|n| !n.is_token()).count() == 0
                    && c.children().count() == 1 =>
            {
                let name = c.text(text);
                if names.contains(&name) {
                    return None;
                }
                names.push(name);
            }
            K::LParen | K::RParen | K::Comma => {}
            _ => return None,
        }
    }
    let written = &text[first.span().start as usize..last.span().end as usize];
    Some((written, last.text(text), names))
}

/// `match a { V(x..) => match b { V(y..) => body, _ => false }, .. }`:
/// both operands in the same variant compare their payloads in `body`,
/// different variants are unrelated.
fn classify_match<'t>(expr: proverb_syntax::Node<'t>, sides: &Sides<'t>) -> Option<Shape> {
    let text = sides.text;
    type Arm<'t> = (proverb_syntax::Node<'t>, proverb_syntax::Node<'t>);
    fn scrutinee(m: proverb_syntax::Node<'_>) -> Option<proverb_syntax::Node<'_>> {
        m.children()
            .find(|n| !n.is_token() && n.kind() != K::MatchArm)
    }
    fn arms(m: proverb_syntax::Node<'_>) -> Option<Vec<Arm<'_>>> {
        m.children()
            .filter(|n| n.kind() == K::MatchArm)
            .map(|arm| match operands(arm)[..] {
                [pat, body] => Some((pat, body)),
                _ => None,
            })
            .collect()
    }
    if sides.payload.is_some() || scrutinee(expr)?.text(text) != sides.a {
        return None;
    }
    let mut shape = Shape::just(Law::Reflexive);
    for (pat, body) in arms(expr)? {
        let (path, variant, xs) = variant_pattern(pat, text)?;
        if body.kind() != K::MatchExpr || scrutinee(body)?.text(text) != sides.b {
            return None;
        }
        let inner = arms(body)?;
        let (same, rest) = inner.split_first()?;
        let (inner_path, _, ys) = variant_pattern(same.0, text)?;
        if inner_path != path
            || ys.len() != xs.len()
            || xs.iter().chain(&ys).any(|n| *n == sides.a || *n == sides.b)
            || ys.iter().any(|y| xs.contains(y))
        {
            return None;
        }
        match rest {
            [] => {}
            [(wild, other)] if wild.kind() == K::WildPat && other.text(text) == "false" => {}
            _ => return None,
        }
        let inside = Sides {
            text,
            a: sides.a,
            b: sides.b,
            payload: Some((variant, xs, ys)),
        };
        shape = shape.and(classify(same.1, &inside)?);
    }
    Some(shape)
}

/// What the form checks of RFC 0044 found, once per package.
pub(crate) struct Founded {
    pub(crate) diags: Vec<(FileId, Diagnostic)>,
    /// the traits whose implementations define an associated type against
    /// the rule: their projections are not worked out
    pub(crate) rejected: HashSet<ItemId>,
    /// the traits that require themselves
    pub(crate) self_requiring: HashSet<ItemId>,
}

/// The form checks of RFC 0044, once per package.
pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Founded {
    let mut out = Vec::new();
    let mut rejected = HashSet::new();
    let store = &sigs.interner;
    for imp in sigs.impls.iter().filter(|imp| !sigs.done(imp.file)) {
        let Some((Def::Item(interface), _)) = &imp.interface else {
            continue;
        };
        let Some(arguments) = &imp.interface_args else {
            continue;
        };
        let head: Vec<Ty> = std::iter::once(imp.self_ty)
            .chain(arguments.iter().copied())
            .collect();
        let shown_head = show(reader, sigs, &imp.generics, imp.self_ty);
        let at = header(reader, imp.file, imp.node);
        // The structural model of S<P..> is a nominal logical type
        // indexed by P.. (RFC 0044 T6). Only its representation here
        // uses a projection. A replacement model is a real projection.
        let structural = reader.resolved().world.is_model_relation(*interface)
            && matches!(store.kind(imp.self_ty), Kind::Associated(tr, _, args)
            if Some(tr) == sigs.model_trait && store.len(args) == 1
            && matches!(store.kind(store.at(args, 0)), Kind::Adt(id, _)
                if sigs.adts.get(&id).is_some_and(|a| !a.logical))
            && !crate::projection::replaced_model(sigs, store, store.at(args, 0))
            && !names_associated(store, store.at(args, 0)));
        if (!structural && names_associated(store, imp.self_ty))
            || arguments.iter().any(|t| names_associated(store, *t))
        {
            out.push((
                imp.file,
                Diagnostic::new(
                    codes::UNFOUNDED_QUERY,
                    "an implemented trait or type names an associated type",
                    at,
                    "this implementation",
                )
                .note("an implementation is chosen by the types it is written for; an associated type is not one until it is worked out")
                .help("implement the trait for the types written out"),
            ));
            continue;
        }
        let head_params = params(store, &imp.generics, &head);
        for b in &imp.bounds {
            if let Some(d) = bound(reader, sigs, imp, b, &head, &head_params, &shown_head, at) {
                out.push((imp.file, d));
            }
        }
        // a binding `N = U` of a bound names no associated type, and only
        // parameters the implemented type and trait name
        for e in &imp.equalities {
            let binding = reader.node(e.file, e.node);
            let written = binding.text(reader.text(e.file));
            if names_associated(store, e.value) {
                out.push((
                    imp.file,
                    Diagnostic::new(
                        codes::UNFOUNDED_QUERY,
                        format!("the binding `{written}` names an associated type"),
                        binding.span(),
                        "in a bound of this implementation",
                    )
                    .note(format!(
                        "an associated type may be any type, larger than `{shown_head}`, so finding this implementation might never end"
                    ))
                    .help("fix it to a type written out"),
                ));
            } else if let Some(&fresh) = params(store, &imp.generics, &[e.value])
                .iter()
                .find(|p| !head_params.contains(p))
            {
                let name = imp.generics.get(fresh).map_or("_", |g| g.name.as_str());
                let implemented = if head.len() > 1 {
                    format!(
                        "the implementation of `{}` for `{shown_head}`",
                        reader.resolved().world.item(*interface).name
                    )
                } else {
                    format!("`{shown_head}`")
                };
                out.push((
                    imp.file,
                    Diagnostic::new(
                        codes::UNFOUNDED_QUERY,
                        format!("the binding `{written}` names `{name}`, which {implemented} does not name"),
                        binding.span(),
                        "in a bound of this implementation",
                    )
                    .help(format!("fix it to a type `{shown_head}` names")),
                ));
            }
        }
        // the associated types it defines, then the trait's defaults it takes
        let defaults = sigs
            .traits
            .get(interface)
            .map(|tr| {
                tr.associated
                    .iter()
                    .filter(|a| !imp.associated.iter().any(|own| own.name == a.name))
                    .filter_map(|a| Some((a.value?, a.node, true)))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let own = imp
            .associated
            .iter()
            .filter_map(|a| Some((a.value?, a.node, false)));
        for (value, node, default) in own.chain(defaults) {
            let mut store = crate::ty::Types::new(&sigs.interner);
            let value = if default {
                store.subst(value, &head)
            } else {
                value
            };
            let Some(d) = definition(reader, imp, &mut store, value, &head, &shown_head) else {
                continue;
            };
            let at = if default {
                at
            } else {
                let decl = reader.node(imp.file, node);
                decl.children()
                    .find(|n| crate::items::is_type_node(n.kind()))
                    .map_or(decl.span(), |n| n.span())
            };
            let mut d = d;
            d.primary.span = at;
            if default {
                d = d
                    .note("the definition is the trait's default, which this implementation takes");
            }
            rejected.insert(*interface);
            out.push((imp.file, d));
        }
    }
    let (cycles, self_requiring) = acyclic(reader, sigs);
    // a cycle through a done file's trait is only of done files' traits
    out.extend(cycles.into_iter().filter(|(file, _)| !sigs.done(*file)));
    Founded {
        diags: out,
        rejected,
        self_requiring,
    }
}

#[allow(clippy::too_many_arguments)]
fn bound(
    reader: &Reader<'_>,
    sigs: &Sigs,
    imp: &ImplSig,
    b: &TraitApplication,
    head: &[Ty],
    head_params: &[usize],
    shown_head: &str,
    at: Span,
) -> Option<Diagnostic> {
    let store = &sigs.interner;
    let goal: Vec<Ty> = std::iter::once(b.receiver)
        .chain(b.arguments.iter().copied())
        .collect();
    let shown = show_goal(reader, sigs, &imp.generics, b);
    if goal.iter().any(|t| names_associated(store, *t)) {
        return Some(
            Diagnostic::new(
                codes::UNFOUNDED_QUERY,
                format!("the bound `{shown}` names an associated type"),
                at,
                "in this implementation",
            )
            .note(format!(
                "an associated type may be any type, larger than `{shown_head}`, so finding this implementation might never end"
            ))
            .help(format!("require the trait of a part of `{shown_head}`, such as one of its type parameters")),
        );
    }
    if let Some(&fresh) = params(store, &imp.generics, &goal)
        .iter()
        .find(|p| !head_params.contains(p))
    {
        let name = imp.generics.get(fresh).map_or("_", |g| g.name.as_str());
        return Some(
            Diagnostic::new(
                codes::UNFOUNDED_QUERY,
                format!("the bound `{shown}` names `{name}`, which the implemented type and trait do not name"),
                at,
                "in this implementation",
            )
            .help(format!("require the trait of a part of `{shown_head}`")),
        );
    }
    match below(store, &imp.generics, &goal, head) {
        Ok(()) => None,
        Err(why) => {
            let message = match why {
                NotBelow::MoreOften(p) => {
                    let name = imp.generics.get(p).map_or("_", |g| g.name.as_str());
                    format!(
                        "the bound `{shown}` names `{name}` more often than `{shown_head}` does"
                    )
                }
                NotBelow::Size => {
                    format!("the bound `{shown}` is not smaller than `{shown_head}`")
                }
            };
            Some(
                Diagnostic::new(codes::UNFOUNDED_QUERY, message, at, "in this implementation")
                    .note(format!(
                        "an implementation for `{shown_head}` may require a trait only of smaller types, so that finding implementations ends"
                    ))
                    .help(format!("require the trait of a part of `{shown_head}`, such as one of its type parameters")),
            )
        }
    }
}

/// The first projection of an associated type definition against
/// `core.check.impl.founded.assoc`.
fn definition(
    reader: &Reader<'_>,
    imp: &ImplSig,
    store: &mut crate::ty::Types<'_>,
    value: Ty,
    head: &[Ty],
    shown_head: &str,
) -> Option<Diagnostic> {
    let generics = &imp.generics;
    let list = |store: &crate::ty::Types<'_>, l| {
        (0..store.len(l))
            .map(|i| store.at(l, i))
            .collect::<Vec<_>>()
    };
    match store.kind(value) {
        Kind::Associated(tr, member, l) => {
            let goal = list(store, l);
            let shown = crate::show_in(reader, store, generics, value);
            if goal.iter().any(|t| names_associated(store, *t)) {
                return Some(
                    Diagnostic::new(
                        codes::UNFOUNDED_QUERY,
                        format!("`{shown}` is an associated type of an associated type"),
                        Span::at(0),
                        "this definition",
                    )
                    .help("name the associated type of a part of the implemented type"),
                );
            }
            let _ = (tr, member);
            if below(store, generics, &goal, head).is_err() {
                return Some(
                    Diagnostic::new(
                        codes::UNFOUNDED_QUERY,
                        format!("the receiver of `{shown}` is not smaller than `{shown_head}`"),
                        Span::at(0),
                        "this definition",
                    )
                    .note(format!(
                        "an associated type of `{shown_head}` may name the associated types of smaller types only, so that working it out ends"
                    ))
                    .help("define it through a part of the implemented type, or write the type out"),
                );
            }
            None
        }
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => list(store, l)
            .into_iter()
            .find_map(|t| definition(reader, imp, store, t, head, shown_head)),
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) => {
            definition(reader, imp, store, e, head, shown_head)
        }
        Kind::Arrow(a, b) => definition(reader, imp, store, a, head, shown_head)
            .or_else(|| definition(reader, imp, store, b, head, shown_head)),
        Kind::FnPtr(l, r, _) => list(store, l)
            .into_iter()
            .chain([r])
            .find_map(|t| definition(reader, imp, store, t, head, shown_head)),
        _ => None,
    }
}

/// `core.check.trait.acyclic`: the traits a trait requires, through its
/// supertraits and `where` clause, never lead back to it.
fn acyclic(reader: &Reader<'_>, sigs: &Sigs) -> (Vec<(FileId, Diagnostic)>, HashSet<ItemId>) {
    let mut ids: Vec<ItemId> = sigs.traits.keys().copied().collect();
    ids.sort_by_key(|id| id.0);
    let index: std::collections::HashMap<ItemId, usize> =
        ids.iter().enumerate().map(|(i, id)| (*id, i)).collect();
    let edges: Vec<Vec<usize>> = ids
        .iter()
        .map(|id| {
            let mut e: Vec<usize> = sigs.traits[id]
                .bounds
                .iter()
                .filter_map(|b| index.get(&b.interface).copied())
                .collect();
            e.sort_unstable();
            e.dedup();
            e
        })
        .collect();
    let mut out = Vec::new();
    let mut cyclic = HashSet::new();
    let looping = on_cycle(&edges);
    for (i, id) in ids.iter().enumerate() {
        // a path from the trait back to it, by breadth
        let Some(path) = looping[i].then(|| path_back(&edges, i)).flatten() else {
            continue;
        };
        cyclic.insert(*id);
        let tr = &sigs.traits[id];
        let name = |k: usize| reader.resolved().world.item(ids[k]).name.clone();
        let decl = reader.node(tr.file, tr.node);
        let at = decl.child(K::Ident).map_or(decl.span(), |n| n.span());
        let chain = path
            .iter()
            .map(|&k| format!("`{}`", name(k)))
            .collect::<Vec<_>>()
            .join(" requires ");
        out.push((
            tr.file,
            Diagnostic::new(
                codes::TRAIT_REQUIRES_ITSELF,
                format!("the trait `{}` requires itself", name(i)),
                at,
                "required again through its own requirements",
            )
            .note(chain)
            .help("remove one of these supertraits or `where` bounds"),
        ));
    }
    (out, cyclic)
}

/// Which nodes lie on a cycle: in a strongly connected component of more
/// than one node, or with an edge to themselves (Tarjan, one pass, no
/// recursion). Only those need `path_back`.
pub(crate) fn on_cycle(edges: &[Vec<usize>]) -> Vec<bool> {
    const NONE: usize = usize::MAX;
    let n = edges.len();
    let (mut index, mut low) = (vec![NONE; n], vec![0; n]);
    let (mut on_stack, mut stack) = (vec![false; n], Vec::new());
    let mut out = vec![false; n];
    let mut next = 0;
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        // each frame: a node and how many of its edges are walked
        let mut frames = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut k)) = frames.last_mut() {
            if let Some(&w) = edges[v].get(*k) {
                *k += 1;
                if w == v {
                    out[v] = true;
                }
                if index[w] == NONE {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(u, _)) = frames.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == index[v] {
                let mut component = Vec::new();
                loop {
                    let w = stack.pop().expect("v is on the stack");
                    on_stack[w] = false;
                    component.push(w);
                    if w == v {
                        break;
                    }
                }
                if component.len() > 1 {
                    for w in component {
                        out[w] = true;
                    }
                }
            }
        }
    }
    out
}

/// The shortest path from `start` back to it, both ends included.
pub(crate) fn path_back(edges: &[Vec<usize>], start: usize) -> Option<Vec<usize>> {
    let mut from = vec![usize::MAX; edges.len()];
    let mut queue = std::collections::VecDeque::new();
    for &n in &edges[start] {
        if n == start {
            return Some(vec![start, start]);
        }
        if from[n] == usize::MAX {
            from[n] = start;
            queue.push_back(n);
        }
    }
    while let Some(n) = queue.pop_front() {
        for &m in &edges[n] {
            if m == start {
                let mut path = vec![start];
                let mut k = n;
                while k != start {
                    path.push(k);
                    k = from[k];
                }
                path.push(start);
                let last = path.len() - 1;
                path[1..last].reverse();
                return Some(path);
            }
            if from[m] == usize::MAX {
                from[m] = n;
                queue.push_back(m);
            }
        }
    }
    None
}

/// Each requirement of an implementation's trait, its supertraits and the
/// bounds of its `where` clause, met where the implementation is declared
/// (`core.check.trait.acyclic`): by the implementation's own bounds and
/// what they require, or by other implementations.
pub(crate) fn requirements(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for (i, imp) in sigs.impls.iter().enumerate() {
        if sigs.done(imp.file) {
            continue;
        }
        let Some(app) = imp.application() else {
            continue;
        };
        let Some(tr) = sigs.traits.get(&app.interface) else {
            continue;
        };
        let world = &reader.resolved().world;
        let file = world.file(imp.file);
        if world.is_lang(app.interface, "logic.partial_equiv")
            && !world.in_std(file.module)
            && !imp.methods.is_empty()
            && relation_shape(reader, sigs, imp).is_none()
        {
            out.push((imp.file,Diagnostic::new(codes::GENERIC_REQUIREMENT,
                "cannot establish symmetry and transitivity for this `PartialEquiv` implementation",
                header(reader,imp.file,imp.node),"the relation needs both laws")
                .help("derive the relation, or compare corresponding fields on both operands")));
        }
        let mut requirements = tr
            .bounds
            .iter()
            .chain(tr.associated.iter().flat_map(|a| &a.bounds))
            .peekable();
        if (requirements.peek().is_none() && tr.equalities.is_empty())
            || tr.generics.len() != app.arguments.len()
        {
            continue;
        }
        let mut store = crate::ty::Types::new(&sigs.interner);
        let head: Vec<Ty> = std::iter::once(app.receiver)
            .chain(app.arguments.iter().copied())
            .collect();
        let mut solver = Solver {
            sigs,
            own: Some(crate::items::ImplId(i as u32)),
            assumed: Vec::new(),
        };
        solver.assume(&mut store, &imp.bounds);
        // An associated bound has the projection as its receiver.
        // Substitution followed by normalization in the implementation's
        // scope checks its actual output, even if the trait is never used.
        for r in requirements {
            let goal = TraitApplication {
                interface: r.interface,
                receiver: store.subst(r.receiver, &head),
                arguments: r.arguments.iter().map(|t| store.subst(*t, &head)).collect(),
            };
            if solver.requirement(reader, &mut store, &goal) {
                continue;
            }
            let trait_name = &reader.resolved().world.item(app.interface).name;
            let goal = solver.normal(&mut store, &goal);
            let shown = show_goal_in(reader, &store, &imp.generics, &goal);
            let written = show_goal(reader, sigs, &tr_scope(tr), r);
            out.push((
                imp.file,
                Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!("this implementation of `{trait_name}` needs `{shown}`, which no bound or implementation gives"),
                    header(reader, imp.file, imp.node),
                    "the requirement is not met here",
                )
                .note(format!("`{trait_name}` requires `{written}` of every type that implements it"))
                .help("implement that trait for the type, or bound the implementation's type parameters so that it holds"),
            ));
        }
        if !world.in_std(file.module)
            && let Some(reason) = solver.comparison_law(reader, &mut store, &app)
        {
            out.push((imp.file, Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("cannot establish `{}`", world.item(app.interface).name),
                header(reader, imp.file, imp.node), reason,
            ).help("derive the relation and its laws together, or compare both whole values with `===`")));
        }
        // what the trait's bounds fix, `trait A: B<N = U>`, holds of the
        // implemented type: by its implementations or its own bounds
        let own = Some(crate::items::ImplId(i as u32));
        for e in &tr.equalities {
            let projection = store.subst(e.projection, &head);
            let value = store.subst(e.value, &head);
            let fixed = |store: &mut crate::ty::Types<'_>, t: Ty| {
                let t = crate::projection::direct(sigs, store, own, t);
                imp.equalities
                    .iter()
                    .find(|q| q.projection == t)
                    .map_or(t, |q| q.value)
            };
            let (is, wanted) = (fixed(&mut store, projection), fixed(&mut store, value));
            if is == wanted {
                continue;
            }
            let trait_name = &reader.resolved().world.item(app.interface).name;
            let show = |t| crate::show_in(reader, &store, &imp.generics, t);
            let binding = reader.node(e.file, e.node);
            let written = binding.text(reader.text(e.file));
            let message = if matches!(store.kind(is), Kind::Associated(..)) {
                format!(
                    "this implementation of `{trait_name}` needs `{}` to be `{}`, which is not known here",
                    show(projection),
                    show(wanted)
                )
            } else {
                format!(
                    "this implementation of `{trait_name}` needs `{}` to be `{}`, and it is `{}`",
                    show(projection),
                    show(wanted),
                    show(is)
                )
            };
            out.push((
                imp.file,
                Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    message,
                    header(reader, imp.file, imp.node),
                    "the requirement is not met here",
                )
                .note(format!(
                    "`{trait_name}` requires `{written}` of every type that implements it"
                ))
                .help("define the associated type as the trait requires"),
            ));
        }
    }
    out
}

/// The parameters in scope in a trait's declaration: `Self`, then its own.
fn tr_scope(tr: &crate::items::TraitSig) -> Vec<Generic> {
    std::iter::once(crate::items::self_generic())
        .chain(tr.generics.iter().cloned())
        .collect()
}

/// Whether a requirement holds, by a single lookup per step: an assumed
/// bound, or the implementation whose head matches with its own bounds
/// holding in turn. The form rules make every chain of steps end.
struct Solver<'s> {
    sigs: &'s Sigs,
    /// the implementation being checked: it never gives its own trait's
    /// requirements
    own: Option<crate::items::ImplId>,
    assumed: Vec<TraitApplication>,
}

/// More requirements than this many a declaration never assumes, unless
/// its traits require one another without end, which is reported.
const ASSUMED_LIMIT: usize = 256;

impl Solver<'_> {
    /// For a derived law, each compared field needs the same law. A
    /// handwritten relation can also establish exactness definitionally.
    /// Do not infer a law just because the marker impl was written.
    fn comparison_law(
        &mut self,
        reader: &Reader<'_>,
        store: &mut crate::ty::Types<'_>,
        goal: &TraitApplication,
    ) -> Option<String> {
        use crate::check::CallImpl;
        let w = &reader.resolved().world;
        if !w.is_lang(goal.interface, "logic.equiv") {
            return None;
        }
        let partial = TraitApplication {
            interface: w.lang_item("logic.partial_equiv")?,
            receiver: goal.receiver,
            arguments: vec![],
        };
        let Some(evidence) = self.evidence(store, &partial, 0) else {
            return None; // diagnosed as a missing prerequisite
        };
        let failure = || Some("equivalence must be reflexive".to_owned());
        let CallImpl::Impl { id, .. } = evidence else {
            return failure();
        };
        let relation = &self.sigs.impls[id.0 as usize];
        let Some(shape) = relation_shape(reader, self.sigs, relation) else {
            return failure();
        };
        if shape.law < Law::Reflexive {
            return failure();
        }
        if shape.parts.is_empty() {
            return None;
        }
        let (carrier, projection) = match store.kind(goal.receiver) {
            Kind::Associated(owner, member, args) if Some(owner) == self.sigs.model_trait => {
                (store.at(args, 0), Some((owner, member)))
            }
            _ => (goal.receiver, None),
        };
        let Kind::Adt(item, args) = store.kind(carrier) else {
            return failure();
        };
        let adt = self.sigs.adts.get(&item)?;
        let args = store.list(args).to_vec();
        for part in &shape.parts {
            let field = match part {
                Part::Field(name) => adt
                    .fields
                    .iter()
                    .find(|f| !f.proof && f.name == *name)
                    .map(|f| f.ty),
                Part::Payload(variant, i) => adt
                    .variants
                    .iter()
                    .find(|v| v.name == *variant)
                    .and_then(|v| v.payload.get(*i).copied()),
            };
            let Some(field) = field else {
                return failure();
            };
            let mut receiver = store.subst(field, &args);
            if let Some((owner, member)) = projection {
                let params = store.mk_list(&[receiver]);
                receiver = store.mk(Kind::Associated(owner, member, params));
            }
            let required = TraitApplication {
                receiver,
                interface: goal.interface,
                arguments: vec![],
            };
            if !self.holds(store, &required, 0) {
                return Some(format!(
                    "every compared component needs `{}`",
                    w.item(goal.interface).name
                ));
            }
        }
        None
    }

    /// Assume `bounds`, and what each one's trait requires, in turn.
    fn assume(&mut self, store: &mut crate::ty::Types<'_>, bounds: &[TraitApplication]) {
        let mut todo: Vec<TraitApplication> = bounds.to_vec();
        while let Some(b) = todo.pop() {
            if self.assumed.contains(&b) || self.assumed.len() > ASSUMED_LIMIT {
                continue;
            }
            if let Some(tr) = self.sigs.traits.get(&b.interface) {
                let args: Vec<Ty> = std::iter::once(b.receiver)
                    .chain(b.arguments.iter().copied())
                    .collect();
                for r in &tr.bounds {
                    todo.push(TraitApplication {
                        interface: r.interface,
                        receiver: store.subst(r.receiver, &args),
                        arguments: r.arguments.iter().map(|t| store.subst(*t, &args)).collect(),
                    });
                }
            }
            let b = self.normal(store, &b);
            self.assumed.push(b);
        }
    }

    fn normal(&self, store: &mut crate::ty::Types<'_>, g: &TraitApplication) -> TraitApplication {
        TraitApplication {
            interface: g.interface,
            receiver: crate::projection::direct(self.sigs, store, self.own, g.receiver),
            arguments: g
                .arguments
                .iter()
                .map(|t| crate::projection::direct(self.sigs, store, self.own, *t))
                .collect(),
        }
    }

    fn requirement(
        &mut self,
        reader: &Reader<'_>,
        store: &mut crate::ty::Types<'_>,
        goal: &TraitApplication,
    ) -> bool {
        if self.holds(store, goal, 0) {
            return true;
        }
        // Compiler-provided permissions have no source impl to select.
        if !goal.arguments.is_empty()
            || !reader.resolved().world.is_lang(goal.interface, "fungible")
        {
            return false;
        }
        let goal = self.normal(store, goal);
        match store.kind(goal.receiver) {
            Kind::Proof => true,
            Kind::Tuple(parts) => (0..store.len(parts)).all(|i| {
                let receiver = store.at(parts, i);
                self.requirement(
                    reader,
                    store,
                    &TraitApplication {
                        receiver,
                        ..goal.clone()
                    },
                )
            }),
            _ => false,
        }
    }

    // Follow only the projections in the requested type. Eagerly extending
    // assumptions would diverge on a declaration like `type Next: Chain`.
    fn assumed_bound(&self, store: &mut crate::ty::Types<'_>, goal: &TraitApplication) -> bool {
        if self.assumed.contains(goal) {
            return true;
        }
        let Kind::Associated(owner, token, parts) = store.kind(goal.receiver) else {
            return false;
        };
        let Some(member) = self
            .sigs
            .traits
            .get(&owner)
            .and_then(|tr| tr.associated.iter().find(|a| a.token == token))
        else {
            return false;
        };
        let args: Vec<_> = (0..store.len(parts)).map(|i| store.at(parts, i)).collect();
        let Some((&receiver, arguments)) = args.split_first() else {
            return false;
        };
        let parent = TraitApplication {
            interface: owner,
            receiver,
            arguments: arguments.to_vec(),
        };
        self.assumed_bound(store, &parent)
            && member.bounds.iter().any(|b| {
                b.interface == goal.interface && {
                    let bound = TraitApplication {
                        interface: b.interface,
                        receiver: store.subst(b.receiver, &args),
                        arguments: b.arguments.iter().map(|&t| store.subst(t, &args)).collect(),
                    };
                    self.normal(store, &bound) == *goal
                }
            })
    }

    fn holds(
        &mut self,
        store: &mut crate::ty::Types<'_>,
        goal: &TraitApplication,
        depth: usize,
    ) -> bool {
        self.evidence(store, goal, depth).is_some()
    }

    /// What meets `goal`: an assumed bound (or the model every type has),
    /// or the implementation whose head matches, at the arguments the
    /// match finds, with what meets its own bounds in turn.
    fn evidence(
        &mut self,
        store: &mut crate::ty::Types<'_>,
        goal: &TraitApplication,
        depth: usize,
    ) -> Option<crate::check::CallImpl> {
        use crate::check::CallImpl;
        if depth > ASSUMED_LIMIT {
            return None;
        }
        let goal = self.normal(store, goal);
        // every type has a model (`types.logical.model.structural`)
        if Some(goal.interface) == self.sigs.model_trait || self.assumed_bound(store, &goal) {
            return Some(CallImpl::Bound(goal));
        }
        let actual: Vec<Ty> = std::iter::once(goal.receiver)
            .chain(goal.arguments.iter().copied())
            .collect();
        for &id in self
            .sigs
            .impls_of_trait
            .get(&goal.interface)
            .into_iter()
            .flatten()
        {
            let imp = &self.sigs.impls[id.0 as usize];
            let Some(app) = imp.application() else {
                continue;
            };
            if app.interface != goal.interface || app.arguments.len() != goal.arguments.len() {
                continue;
            }
            let pattern: Vec<Ty> = std::iter::once(app.receiver)
                .chain(app.arguments.iter().copied())
                .collect();
            let mut subst: Vec<Option<Ty>> = vec![None; imp.generics.len()];
            if !pattern
                .iter()
                .zip(&actual)
                .all(|(p, a)| matches(store, *p, *a, &mut subst))
            {
                continue;
            }
            let Some(subst) = subst
                .into_iter()
                .zip(&imp.generics)
                .map(|(t, g)| t.or((g.kind != GenericKind::Type).then(|| store.mk(Kind::Unknown))))
                .collect::<Option<Vec<Ty>>>()
            else {
                continue;
            };
            let bounds: Vec<TraitApplication> = imp
                .bounds
                .iter()
                .map(|b| TraitApplication {
                    interface: b.interface,
                    receiver: store.subst(b.receiver, &subst),
                    arguments: b
                        .arguments
                        .iter()
                        .map(|t| store.subst(*t, &subst))
                        .collect(),
                })
                .collect();
            let nested: Option<Vec<CallImpl>> = bounds
                .iter()
                .map(|b| self.evidence(store, b, depth + 1))
                .collect();
            if let Some(nested) = nested {
                return Some(CallImpl::Impl {
                    id,
                    args: subst,
                    nested,
                });
            }
        }
        None
    }
}

/// Logical relations can have structural models as receivers. Resolve
/// those by the same rules as the trait's model requirements.
pub(crate) fn relation_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    scope: &crate::items::FnSig,
    goal: &TraitApplication,
) -> Option<crate::check::CallImpl> {
    let mut solver = Solver {
        sigs,
        own: scope.owner,
        assumed: Vec::new(),
    };
    solver.assume(store, &scope.bounds);
    if let Some(found) = solver.evidence(store, goal, 0) {
        return Some(found);
    }
    // A missing prerequisite of the enclosing implementation is reported
    // once at its header by requirements(), even if its contract uses it.
    let owner = sigs.impls[scope.owner?.0 as usize].application()?;
    solver.assume(store, &[owner]);
    let goal = solver.normal(store, goal);
    solver
        .assumed
        .contains(&goal)
        .then_some(crate::check::CallImpl::Bound(goal))
}

/// What meets each `where` bound of the trait an implementation
/// implements (a bound whose receiver is not one of the trait's
/// parameters), at the implementation's type and arguments, in the trait's
/// order: an implementation found by its head, or a bound of the
/// implementation (or the model every type has). `None` for one not met;
/// that is reported once per package (`requirements`). The types are in
/// `store`.
pub(crate) fn where_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    id: crate::items::ImplId,
) -> Vec<Option<crate::check::CallImpl>> {
    let imp = &sigs.impls[id.0 as usize];
    let Some(app) = imp.application() else {
        return Vec::new();
    };
    let Some(tr) = sigs.traits.get(&app.interface) else {
        return Vec::new();
    };
    let head: Vec<Ty> = std::iter::once(app.receiver)
        .chain(app.arguments.iter().copied())
        .collect();
    let mut solver = Solver {
        sigs,
        own: Some(id),
        assumed: Vec::new(),
    };
    solver.assume(store, &imp.bounds);
    let wheres: Vec<&TraitApplication> = tr
        .bounds
        .iter()
        .filter(|r| !matches!(store.kind(r.receiver), Kind::Param(_)))
        .collect();
    wheres
        .into_iter()
        .map(|r| {
            let goal = TraitApplication {
                interface: r.interface,
                receiver: store.subst(r.receiver, &head),
                arguments: r.arguments.iter().map(|t| store.subst(*t, &head)).collect(),
            };
            solver.evidence(store, &goal, 0)
        })
        .collect()
}

/// What meets each supertrait with logical members of the trait an
/// implementation implements, at its receiver and arguments, under its
/// bounds: an interface may take those dictionaries (`core.check.trait`),
/// so the implementation's witness takes them too. Each is the supertrait
/// and its evidence, `None` where it is not met.
pub(crate) fn super_evidence(
    sigs: &Sigs,
    store: &mut crate::ty::Types<'_>,
    id: crate::items::ImplId,
) -> Vec<(ItemId, Option<crate::check::CallImpl>)> {
    let imp = &sigs.impls[id.0 as usize];
    let Some(app) = imp.application() else {
        return Vec::new();
    };
    let Some(tr) = sigs.traits.get(&app.interface) else {
        return Vec::new();
    };
    let head: Vec<Ty> = std::iter::once(app.receiver)
        .chain(app.arguments.iter().copied())
        .collect();
    let mut solver = Solver {
        sigs,
        own: Some(id),
        assumed: Vec::new(),
    };
    solver.assume(store, &imp.bounds);
    // a trait whose witness has fields: one with logical members, or a
    // `where` bound, not on `Self`, of such a trait (`gen.trait.where`)
    fn logical(sigs: &Sigs, store: &crate::ty::Types<'_>, i: &ItemId, depth: u32) -> bool {
        sigs.traits.get(i).is_some_and(|t| {
            t.methods.iter().any(|m| sigs.fns[m.0 as usize].logic)
                || (depth < 16
                    && t.bounds.iter().any(|r| {
                        !matches!(store.kind(r.receiver), Kind::Param(0))
                            && logical(sigs, store, &r.interface, depth + 1)
                    }))
        })
    }
    // the supertraits, transitively, each at the receiver and the
    // arguments its subtrait gives it
    let mut goals: Vec<TraitApplication> = vec![];
    let mut todo: Vec<(&crate::items::TraitSig, Vec<Ty>)> = vec![(tr, head)];
    while let Some((t, head)) = todo.pop() {
        let on_self: Vec<&TraitApplication> = t
            .bounds
            .iter()
            .filter(|r| matches!(store.kind(r.receiver), Kind::Param(0)))
            .collect();
        for r in on_self {
            let goal = TraitApplication {
                interface: r.interface,
                receiver: store.subst(r.receiver, &head),
                arguments: r.arguments.iter().map(|t| store.subst(*t, &head)).collect(),
            };
            if goals.iter().any(|g| g.interface == goal.interface) {
                continue;
            }
            if let Some(s) = sigs.traits.get(&goal.interface) {
                let next = std::iter::once(goal.receiver)
                    .chain(goal.arguments.iter().copied())
                    .collect();
                todo.push((s, next));
            }
            goals.push(goal);
        }
    }
    goals.retain(|g| logical(sigs, store, &g.interface, 0));
    goals
        .into_iter()
        .map(|g| (g.interface, solver.evidence(store, &g, 0)))
        .collect()
}

/// Whether `actual` is `pattern` with its parameters replaced, the
/// replacements recorded in `subst`.
pub(crate) fn matches(
    store: &crate::ty::Types<'_>,
    pattern: Ty,
    actual: Ty,
    subst: &mut [Option<Ty>],
) -> bool {
    if let Kind::Param(i) = store.kind(pattern) {
        return match subst.get_mut(i as usize) {
            Some(slot @ None) => {
                *slot = Some(actual);
                true
            }
            Some(Some(t)) => *t == actual,
            None => false,
        };
    }
    let lists = |p, a, subst: &mut [Option<Ty>]| {
        store.len(p) == store.len(a)
            && (0..store.len(p)).all(|i| matches(store, store.at(p, i), store.at(a, i), subst))
    };
    match (store.kind(pattern), store.kind(actual)) {
        (Kind::Tuple(p), Kind::Tuple(a)) => lists(p, a, subst),
        (Kind::Adt(x, p), Kind::Adt(y, a)) if x == y => lists(p, a, subst),
        (Kind::Associated(x, m, p), Kind::Associated(y, n, a)) if x == y && m == n => {
            lists(p, a, subst)
        }
        (Kind::Std(x, p), Kind::Std(y, a)) if x == y => lists(p, a, subst),
        (Kind::Array(p, n), Kind::Array(a, m)) if n == m => matches(store, p, a, subst),
        (Kind::Slice(p), Kind::Slice(a)) => matches(store, p, a, subst),
        (Kind::Lent(p, x), Kind::Lent(a, y)) if x == y => matches(store, p, a, subst),
        (Kind::FnPtr(p, r, x), Kind::FnPtr(a, s, y)) if x == y => {
            lists(p, a, subst) && matches(store, r, s, subst)
        }
        _ => pattern == actual,
    }
}
