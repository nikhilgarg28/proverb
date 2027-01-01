//! Expand callback literals using provisional
//! type information. Only the second, ordinary check can admit generated code.
use proverb_resolve::organization::FileInput;
use proverb_resolve::{Def, FileId, Resolved, captures};
use proverb_syntax::{
    Kind as K, Node, Span,
    diag::Invented,
    expansion::{Input, Tokens, expand_expressions},
    quote,
};
use proverb_types::{
    Body, BodyCall, Ending, FnId, FnSig, Generic, GenericKind, Kind, Mode, Selected, Sigs, Std,
    View, closure_inputs, closure_interface, items::contract_entries, takes_closure,
};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex};

mod constants;
pub(super) mod diagnostics;
mod logic;
mod parameters;

type Edit = (u32, Tokens, Tokens);

/// The signature of a function. Its spans can be those of an earlier
/// revision, and nothing here reads them.
fn signature(sigs: &Sigs, id: FnId) -> &FnSig {
    let row = sigs.fns.original(id.0 as usize);
    row.expect("a function of this revision")
}

/// The binding or field that holds what the token `n` captures, in items
/// called `prefix`. A captured receiver and the generated method's receiver
/// are distinct.
fn capture_name(n: Node<'_>, src: &Input<'_>, prefix: &str) -> Tokens {
    if n.kind() == K::SelfLower {
        return Tokens::invented(format!("{prefix}Outer"), n, src);
    }
    // In the body, the name of an entry is the value, whichever way the
    // closure holds it. Only the `x` of `&*x` is a borrow there.
    match entry_of(n) {
        Some(entry) if entry.child(K::Star).is_none() => Tokens::place(n, src),
        _ => Tokens::named(n, src),
    }
}

/// The entry of a closure's list that the token `n` is in.
fn entry_of(n: Node<'_>) -> Option<Node<'_>> {
    std::iter::successors(n.parent(), |n| n.parent())
        .take_while(|n| n.kind() != K::CaptureList)
        .find(|n| n.kind() == K::Capture)
}

/// The `*` between `&` and the name `n` in the entry `&*n`, or nothing.
fn star(n: Node<'_>) -> Tokens {
    match entry_of(n).and_then(|entry| entry.child(K::Star)) {
        Some(_) => Tokens::literal("*"),
        None => Tokens::default(),
    }
}

/// The value that the capture entry with the type `ty` stands for, with its
/// mode (`fn.capture.by-type`): what a call finds for an entry of `needs`.
fn held(ty: Node<'_>, mode: captures::Mode, src: &Input<'_>) -> Tokens {
    let ty = Tokens::capture(ty, src);
    match mode {
        captures::Mode::Shared => quote!("std::perm::held<" [ty] ">()"),
        captures::Mode::Exclusive => quote!("std::perm::held_mut<" [ty] ">()"),
        _ => quote!("std::perm::taken<" [ty] ">()"),
    }
}

fn scalar(kind: Kind) -> Option<Tokens> {
    Some(match kind {
        Kind::Str => Tokens::literal("str"),
        Kind::Never => Tokens::literal("!"),
        Kind::Int(i) => Tokens::ident(i.name()),
        Kind::Bool => Tokens::literal("bool"),
        Kind::Char => Tokens::literal("char"),
        Kind::Float(32) => Tokens::literal("f32"),
        Kind::Float(64) => Tokens::literal("f64"),
        _ => return None,
    })
}

// Spell paths relative to the common ancestor. The ordinary resolver
// checks visibility, including private declarations in sibling modules.
fn module_prefix(
    r: &Resolved,
    from: proverb_resolve::FileId,
    to: proverb_resolve::FileId,
) -> Option<Tokens> {
    let w = &r.world;
    let a = w.module(w.file(from).module);
    let b = w.module(w.file(to).module);
    if a.package != b.package {
        // An item of another crate has a path from here if every module on
        // the way is public and this crate depends on that one directly.
        if !w.exported_module(w.file(to).module) {
            return None;
        }
        let aliases = &w.edges(a.package)?.aliases;
        let (alias, _) = aliases.iter().find(|(_, edge)| edge.0 == b.package)?;
        let mut prefix = quote!("::");
        for segment in std::iter::once(alias).chain(&b.path[1..]) {
            prefix.splice(&Tokens::ident(segment));
            prefix.splice(&quote!("::"));
        }
        return Some(prefix);
    }
    let shared = a
        .path
        .iter()
        .zip(&b.path)
        .take_while(|(l, r)| l == r)
        .count();
    let mut prefix = Tokens::default();
    if a.path.len() == shared && b.path.len() != shared {
        prefix.splice(&quote!("self::"));
    }
    for _ in shared..a.path.len() {
        prefix.splice(&quote!("super::"));
    }
    for segment in &b.path[shared..] {
        prefix.splice(&Tokens::ident(segment));
        prefix.splice(&quote!("::"));
    }
    Some(prefix)
}

fn item_path(
    resolved: &Resolved,
    file_id: proverb_resolve::FileId,
    id: proverb_resolve::ItemId,
) -> Option<Tokens> {
    let world = &resolved.world;
    let file = world.file(file_id);
    let node = world.item(id);
    let mut path = Tokens::default();
    if world.in_std(node.module) {
        for segment in &world.module(node.module).path {
            path.splice(&Tokens::ident(segment));
            path.splice(&Tokens::literal("::"));
        }
    } else if node.module != file.module {
        path = module_prefix(resolved, file_id, node.file)?;
        let other = world.module(node.module).package != world.module(file.module).package;
        if other && !world.visible(node, file_id) {
            return None;
        }
    }
    path.splice(&Tokens::ident(&node.name));
    Some(path)
}
/// The file that generated source goes to.
#[derive(Clone, Copy)]
struct Site<'a> {
    resolved: &'a Resolved,
    file: FileId,
}

impl Site<'_> {
    fn item(self, id: proverb_resolve::ItemId) -> Option<Tokens> {
        item_path(self.resolved, self.file, id)
    }

    /// The name of an associated type of a trait.
    fn member(self, interface: proverb_resolve::ItemId, token: u32) -> Tokens {
        let world = &self.resolved.world;
        let file = world.item(interface).file;
        let source = world.file(file);
        Tokens::capture(source.parsed.tree.node(token), &source.input(file))
    }
}

// Reconstruct denotable input types in the generated implementation.
// An unresolved projection must wait for an earlier callback to expand.
fn input_type(
    view: &View<'_>,
    ty: proverb_types::Ty,
    scope: &[Generic],
    site: Site<'_>,
) -> Option<Tokens> {
    indexed_type(view, ty, &named(scope), site, &mut |_, _| None)
}

/// How a type says its type parameters.
type Spelled<'a> = dyn Fn(usize) -> Option<Tokens> + 'a;

fn named(scope: &[Generic]) -> impl Fn(usize) -> Option<Tokens> {
    |i| Some(Tokens::ident(&scope.get(i)?.name))
}

// A scoped index has no source spelling outside its introducing block.
// Abstract it in the generated item, preserving identity across fields
// and permission types. Callers without an environment cannot bind one.
fn indexed_type(
    view: &View<'_>,
    ty: proverb_types::Ty,
    scope: &Spelled<'_>,
    site: Site<'_>,
    index: &mut impl FnMut(u32, proverb_resolve::ItemId) -> Option<Tokens>,
) -> Option<Tokens> {
    let kind = view.kind(ty);
    let (mut out, list, end) = match kind {
        Kind::ScopedIndex(key, id) => return index(key, id),
        Kind::Param(i) => return scope(i as usize),
        // an array's length or a const argument
        Kind::Numeral(n) => return Some(Tokens::index(n.try_into().ok()?)),
        Kind::Adt(id, l) => {
            let mut out = site.item(id)?;
            if view.list(l).is_empty() {
                return Some(out);
            }
            out.splice(&Tokens::literal("<"));
            (out, l, ">")
        }
        Kind::FnPtr(inputs, ret, false) => {
            let mut params = Tokens::default();
            let mut needs = Tokens::default();
            let mut gives = Tokens::default();
            for &t in view.list(inputs) {
                let (part, t) = match view.kind(t) {
                    Kind::Entry(t, false) => (&mut needs, t),
                    Kind::Entry(t, true) => (&mut gives, t),
                    _ => (&mut params, t),
                };
                let t = indexed_type(view, t, scope, site, index)?;
                part.splice(&quote!([t] ","));
            }
            let ret = indexed_type(view, ret, scope, site, index)?;
            let entry = |&t: &_| matches!(view.kind(t), Kind::Entry(..));
            if !view.list(inputs).iter().any(entry) {
                return Some(quote!("fn(" [params] ") ->" [ret]));
            }
            // in parentheses, as a pointer type that is a result keeps its
            // contract only there
            return Some(quote!(
                "(fn(" [params] ") -> (" [ret] ") needs(" [needs] ") gives(" [gives] "))"
            ));
        }
        Kind::Lent(inner, mutable) => {
            let ty = indexed_type(view, inner, scope, site, index)?;
            return Some(if mutable {
                quote!("&mut"[ty])
            } else {
                quote!("&"[ty])
            });
        }
        Kind::Slice(elem) => {
            let elem = indexed_type(view, elem, scope, site, index)?;
            return Some(quote!("[" [elem] "]"));
        }
        Kind::Associated(interface, member, arguments, own) if view.list(own).is_empty() => {
            let (&receiver, arguments) = view.list(arguments).split_first()?;
            let receiver = indexed_type(view, receiver, scope, site, index)?;
            let mut bound = site.item(interface)?;
            if !arguments.is_empty() {
                let mut list = Tokens::default();
                for &argument in arguments {
                    let argument = indexed_type(view, argument, scope, site, index)?;
                    list.splice(&quote!([argument] ","));
                }
                bound.splice(&quote!("<" [list] ">"));
            }
            let member = site.member(interface, member);
            return Some(quote!("<" [receiver] "as" [bound] ">::" [member]));
        }
        Kind::Array(elem, len) => {
            let elem = indexed_type(view, elem, scope, site, index)?;
            let len = indexed_type(view, len, scope, site, index)?;
            return Some(quote!("[" [elem] ";" [len] "]"));
        }
        Kind::Std(std, l) => {
            let name = match std {
                Std::Ptr => quote!("::std::mem::Ptr<"),
                Std::Static => quote!("::std::mem::Static<"),
                Std::Snap => quote!("::std::logical::Snap<"),
            };
            (name, l, ">")
        }
        Kind::Tuple(l) => (Tokens::literal("("), l, ")"),
        _ => return scalar(kind),
    };
    for &arg in view.list(list) {
        out.splice(&indexed_type(view, arg, scope, site, index)?);
        out.splice(&Tokens::literal(","));
    }
    out.splice(&Tokens::literal(end));
    Some(out)
}

/// The names a generated item gives to the scoped indices in its types.
struct Indices<'a> {
    /// the generated item's name, which theirs begin with
    prefix: &'a str,
    /// the function the closure stands in: a name counts from there, so it
    /// stays when something before the function changes
    owner: &'a FnSig,
    src: &'a Input<'a>,
    own: &'a Own,
    named: std::collections::BTreeMap<u32, Index>,
}

/// The parameters of the method itself that a closure implements
/// (`fn.closure.generics`). Each call says what they stand for, so they are
/// no part of the closure's type.
struct Own {
    /// what the checker knows each by
    keys: Vec<u32>,
    names: Vec<Tokens>,
}
impl Own {
    fn of(closure: Node<'_>, method: &FnSig, prefix: &str, src: &Input<'_>) -> Option<Self> {
        let parameters = &method.generics[method.inherited_generics..];
        if parameters.iter().any(|g| g.opaque_index.is_none()) {
            return None;
        }
        let keys = needs::keys(closure, parameters.len());
        let Some(list) = closure.child(K::Generics) else {
            let named = |i| Tokens::invented(format!("_{prefix}Own{i}"), closure, src);
            let names = (0..parameters.len()).map(named).collect();
            return Some(Self { keys, names });
        };
        let names = list.children().filter(|p| p.kind() == K::GenericParam);
        let names = names.filter_map(|p| p.child(K::Ident)).collect::<Vec<_>>();
        (names.len() == parameters.len()).then(|| Self {
            keys,
            names: names.iter().map(|n| Tokens::capture(*n, src)).collect(),
        })
    }
}
struct Index {
    /// the opaque type the index belongs to
    of: proverb_resolve::ItemId,
    name: Tokens,
    /// a captured value's type mentions it, so the record takes it too
    held: bool,
    /// a captured value or an input mentions it, so a use of the item
    /// determines it
    fixed: bool,
}
/// Where a type is written in the generated items.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    Field,
    Input,
    Output,
}
impl Indices<'_> {
    /// `ty` as source at `at`, with a name for each scoped index in it.
    fn spell(
        &mut self,
        view: &View<'_>,
        ty: proverb_types::Ty,
        scope: &[Generic],
        site: Site<'_>,
        at: Node<'_>,
        place: Place,
    ) -> Option<Tokens> {
        indexed_type(view, ty, &named(scope), site, &mut |key, id| {
            if let Some(i) = self.own.keys.iter().position(|k| *k == key) {
                return (place == Place::Input).then(|| quote!([&self.own.names[i]]));
            }
            let index = self.named.entry(key).or_insert_with(|| {
                let name = format!("{}Index{}", self.prefix, key.wrapping_sub(self.owner.node));
                Index {
                    of: id,
                    name: Tokens::invented(name, at, self.src),
                    held: false,
                    fixed: false,
                }
            });
            index.held |= place == Place::Field;
            index.fixed |= place != Place::Output;
            (index.of == id).then(|| quote!([index.name]))
        })
    }
}

mod facts;
mod local;
mod needs;

/// A type parameter or logical parameter of the function around a closure.
struct Binder {
    name: String,
    /// the name, as an argument
    argument: Tokens,
    declaration: Tokens,
    /// a type or a value of the logic
    logical: bool,
}

// Reproduce the enclosing type parameters on the anonymous record and
// its impl. The record expression carries an explicit type even when
// the parameter occurs only in the body or signature.
#[derive(Default)]
struct Binders<'a> {
    params: &'a [Generic],
    each: Vec<Binder>,
    declarations: Tokens,
    arguments: Tokens,
    formals: Tokens,
    /// the names alone, as arguments
    names: Tokens,
}
impl<'a> Binders<'a> {
    fn of(owner: &'a FnSig, r: &Resolved, sigs: &Sigs) -> Self {
        let file = r.world.file(owner.file);
        let item = file.parsed.tree.node(owner.node);
        // Those of the implementation come first, as in the signature.
        let mut lists = Vec::new();
        if owner.inherited_generics != 0 {
            let Some(id) = owner.owner else {
                return Self::default();
            };
            let node = sigs.impls[id.0 as usize].node;
            lists.extend(file.parsed.tree.node(node).child(K::Generics));
        }
        lists.extend(item.child(K::Generics));
        if owner.generics.is_empty() || owner.generics.iter().any(|g| g.kind == GenericKind::Const)
        {
            return Self::default();
        }
        let src = &file.input(owner.file);
        let mut each = vec![];
        let params = lists.iter().flat_map(|l| l.children());
        for p in params.filter(|n| n.kind() == K::GenericParam) {
            if p.child(K::Eq).is_some() {
                return Self::default();
            }
            let Some(name) = p.child(K::Ident) else {
                return Self::default();
            };
            let name_text = name.text(src);
            let known = owner.generics.iter().find(|g| g.name == name_text);
            each.push(Binder {
                name: name_text.to_string(),
                logical: known.is_some_and(|g| g.logical || g.kind == GenericKind::Logical),
                argument: Tokens::capture(name, src),
                declaration: Tokens::capture(p, src),
            });
        }
        Self::with(&owner.generics, each)
    }

    fn with(params: &'a [Generic], each: Vec<Binder>) -> Self {
        let mut formals = Tokens::default();
        let mut names = Tokens::default();
        for p in &each {
            formals.splice(&quote!([p.declaration] ","));
            names.splice(&quote!([p.argument] ","));
        }
        Self {
            params,
            each,
            declarations: quote!("<" [formals] ">"),
            arguments: quote!("<" [names] ">"),
            formals,
            names,
        }
    }

    /// The arguments of a closure's type (`mach.type`): the run-time types,
    /// and of the types and values of the logic those that `code` or a bound
    /// of another argument mentions.
    fn mentioned(self, code: &[&Tokens]) -> Self {
        let mut kept: Vec<bool> = (self.each.iter())
            .map(|p| !p.logical || code.iter().any(|t| t.mentions(&p.name)))
            .collect();
        loop {
            let more = (0..kept.len()).find(|&i| {
                let mut bounds = self.each.iter().zip(&kept).filter(|(_, kept)| **kept);
                !kept[i] && bounds.any(|(p, _)| p.declaration.mentions(&self.each[i].name))
            });
            let Some(i) = more else { break };
            kept[i] = true;
        }
        if kept.iter().all(|kept| !kept) {
            return Self::default();
        }
        let each = self.each.into_iter().zip(kept);
        let each = each.filter_map(|(q, kept)| kept.then_some(q)).collect();
        Self::with(self.params, each)
    }
}

fn mode_tokens(mode: Mode) -> Tokens {
    Tokens::literal(match mode {
        Mode::Val => "",
        Mode::Shr => "&",
        Mode::Mut => "&mut",
    })
}

/// The type of a single part, and else the tuple of the parts' types.
fn one_or_tuple(mut types: Vec<Tokens>) -> Tokens {
    if types.len() == 1 {
        return types.swap_remove(0);
    }
    let mut parts = Tokens::default();
    for ty in types {
        parts.splice(&quote!([ty] ","));
    }
    quote!("(" [parts] ")")
}

/// A place that a closure borrows for as long as the function that it is
/// passed to runs.
struct Loan {
    name: Tokens,
    /// `*`, where the body has the name for the borrow and not for the place
    star: Tokens,
    /// the place with its mode, as the call passes it
    place: Tokens,
    ty: Tokens,
    /// a proof about the places before it, not a place
    proof: bool,
}

/// The places that a closure borrows in one mode, and the facts about them.
/// They travel as one argument: a tuple of places, unless there is only one.
#[derive(Default)]
struct Group(Vec<Loan>);

impl Group {
    fn ty(&self) -> Tokens {
        // the facts are about the places by their names
        let named = self.0.iter().any(|loan| loan.proof);
        self.group(|loan| match named && !loan.proof {
            true => quote!([loan.name] ":" [loan.ty]),
            false => quote!([loan.ty]),
        })
    }

    fn argument(&self) -> Tokens {
        self.group(|loan| quote!([loan.place]))
    }

    fn group(&self, part: impl Fn(&Loan) -> Tokens) -> Tokens {
        if let [loan] = self.0.as_slice() {
            return part(loan);
        }
        let mut parts = Tokens::default();
        for loan in &self.0 {
            parts.splice(&quote!([part(loan)] ","));
        }
        quote!("(" [parts] ")")
    }
}

#[derive(Default)]
struct Loans {
    shared: Group,
    exclusive: Group,
}

struct Callback {
    edit: Edit,
    qualified: Tokens,
    mode: Tokens,
}

fn callback(
    round: Round<'_>,
    owner: &FnSig,
    enclosing: &Body,
    call: &BodyCall,
    position: usize,
    closure: Node<'_>,
) -> Option<Callback> {
    let Round {
        resolved,
        checked,
        names,
        ..
    } = round;
    let sigs = &checked.sigs;
    let file_id = owner.file;
    let scope = Binders::of(owner, resolved, sigs);
    let view = View {
        global: &sigs.interner,
        local: &enclosing.local,
    };
    let callee = signature(sigs, call.function);
    let param = callee.params.get(position)?;
    if callee.logic
        || callee.erase
        || param.mode != Mode::Val
        || !matches!(view.kind(param.ty), Kind::Param(_))
    {
        return None;
    }
    let mut bounds = callee.bounds.iter().filter(|b| b.receiver == param.ty);
    let bound = bounds.next()?;
    if bounds.next().is_some() {
        return None;
    }
    let (_, _, inputs) = call
        .callback_inputs
        .iter()
        .find(|(pos, i, _)| *pos == position && *i == closure.index())?;
    let members = closure_interface(sigs, bound.interface)?;
    let method = signature(sigs, members.method);
    let answer = members.answer.map(|id| signature(sigs, id));
    if method.logic
        || method.erase
        || method.written_receiver.is_some()
        || method.ret_mode != Mode::Val
    {
        return None;
    }
    let receiver = match method.receiver?.0 {
        Mode::Shr => Tokens::literal("&self"),
        Mode::Mut => Tokens::literal("&mut self"),
        Mode::Val => Tokens::literal("self"),
    };
    let world = &resolved.world;
    let file = world.file(file_id);
    let src = &file.input(file_id);
    let site = Site {
        resolved,
        file: file_id,
    };
    let path = |id| site.item(id);
    let prefix = names.fresh("ProverbCallback", owner, closure.index());
    let interface = path(bound.interface)?;
    let mut children = closure.children().peekable();
    children.next_if(|n| n.kind() == K::CaptureList);
    children.next_if(|n| n.kind() == K::Generics);
    let params = children.next()?;
    let annotation = if children.next_if(|n| n.kind() == K::Arrow).is_some() {
        Some(children.next()?)
    } else {
        None
    };
    children.next_if(|n| n.kind() == K::Needs);
    let expr = children.next()?;
    let own = Own::of(closure, method, &prefix, src)?;
    let mut indices = Indices {
        prefix: &prefix,
        owner,
        src,
        own: &own,
        named: Default::default(),
    };
    let borrows = takes_closure(sigs, callee, position);
    let taken = closure_inputs(sigs, callee, position, method);
    let types = inputs
        .iter()
        .enumerate()
        .map(|(i, &t)| {
            let spelled = indices.spell(&view, t, scope.params, site, closure, Place::Input);
            spelled.or_else(|| {
                // A result-only type parameter can be constrained by the
                // literal even if the caller does not otherwise mention it.
                if !matches!(view.kind(method.ret), Kind::Param(j) if j as usize==i+1) {
                    return None;
                }
                if let Some(a) = annotation {
                    return Some(Tokens::capture(a, src));
                }
                input_type(
                    &view,
                    *enclosing.exprs.get(&expr.index())?,
                    scope.params,
                    site,
                )
            })
        })
        .collect::<Option<Vec<_>>>()?;
    let mut generics = Tokens::default();
    if !types.is_empty() {
        generics.splice(&Tokens::literal("<"));
        for t in &types {
            generics.splice(&quote!([t] ","));
        }
        generics.splice(&Tokens::literal(">"));
    }
    let def = world.file(method.file);
    let def_src = &def.input(method.file);
    let declaration = def.parsed.tree.node(method.node);
    let refs = &resolved.files[method.file.0 as usize].uses;
    // The result has a name of its own: the closure's input may have the one
    // in the trait.
    let answered = answer.and_then(|_| logic::result_name(declaration));
    let outcome = Tokens::invented(format!("_{prefix}Result"), closure, src);
    // `Self` in `Self::answer`, where `answer` says what the closure answers.
    let asks = |at: u32| {
        let tree = &def.parsed.tree;
        let after = |n: u32| (at + n < declaration.end_index()).then(|| tree.node(at + n));
        tree.node(at).kind() == K::SelfUpper
            && after(1).is_some_and(|n| n.kind() == K::ColonColon)
            && after(3).is_some_and(|n| {
                answer.is_some_and(|a| n.kind() == K::Ident && n.text(def_src) == a.name)
            })
    };
    // An entry or a clause of the method's contract, as the implementation
    // states it.
    let restate = |part: Node<'_>, inputs: &[(u32, Tokens)]| {
        let imports = parameters::paths(resolved, file_id, method.file, part)?;
        Some(Tokens::capture_with(part, def_src, |at| {
            if let Some(path) = imports.get(&at) {
                return Some(quote!([path]));
            }
            // The caller's file need not import the trait.
            if asks(at) {
                return Some(quote!("<Self as" [interface] [generics] ">"));
            }
            let Def::Local(l) = refs.within(at..at + 1).first()?.def else {
                return None;
            };
            if let Some((_, arg)) = inputs.iter().find(|(d, _)| *d == l.decl) {
                return Some(quote!([arg]));
            }
            if answered.is_some_and(|n| n.index() == l.decl) {
                return Some(quote!([outcome]));
            }
            let i = method.generics.iter().position(|g| g.decl == l.decl)?;
            let arg = match i.checked_sub(method.inherited_generics) {
                Some(i) => own.names.get(i),
                None => types.get(i.checked_sub(1)?),
            };
            arg.map(|arg| quote!([arg]))
        }))
    };
    // The method's parameters with the closure's names for them.
    let mut own_formals = Tokens::default();
    if !own.names.is_empty() {
        let list = declaration.child(K::Generics)?;
        let written = list.children().filter(|p| p.kind() == K::GenericParam);
        for (name, parameter) in own.names.iter().zip(written) {
            let bounds = restate(parameter.child(K::Bounds)?, &[])?;
            own_formals.splice(&quote!([name] ":" [bounds] ","));
        }
    }
    let mut associated = Tokens::default();
    // Substitute every trait parameter, including independent state and
    // input types. The associated output can occur inside a return type.
    // `Self` is the first
    let given = |i: usize| types.get(i.checked_sub(1)?).map(|t| quote!([t]));
    let signature_type = |t| indexed_type(&view, t, &given, site, &mut |_, _| None);
    let inferred = enclosing.exprs.get(&expr.index()).copied();
    let mut set = std::collections::HashSet::new();
    let mut result_type = |t, actual: Option<proverb_types::Ty>| {
        if let Kind::Associated(owner, member, _, _) = view.kind(t)
            && owner == bound.interface
        {
            let f = world.file(world.item(owner).file);
            let member = f.parsed.tree.node(member);
            let name = Tokens::capture(member, &f.input(world.item(owner).file));
            let output = match annotation {
                Some(a) if t == method.ret => Tokens::capture(a, src),
                _ => actual
                    .and_then(|u| {
                        indices.spell(&view, u, scope.params, site, closure, Place::Output)
                    })
                    .or_else(|| types.first().map(|t| quote!([t])))?,
            };
            // one that the result names twice is still one type
            if set.insert(member.index()) {
                associated.splice(&quote!("type" [name] "=" [output] ";"));
            }
            Some(output)
        } else {
            signature_type(t)
        }
    };
    let result = match view.kind(method.ret) {
        Kind::Adt(id, l) if !view.list(l).is_empty() => {
            let mut result = path(id)?;
            result.splice(&Tokens::literal("<"));
            let actual = inferred.and_then(|t| match view.kind(t) {
                Kind::Adt(i, a) if i == id => Some(view.list(a)),
                _ => None,
            });
            for (i, &t) in view.list(l).iter().enumerate() {
                let a = result_type(t, actual.and_then(|ts| ts.get(i).copied()))?;
                result.splice(&quote!([a] ","));
            }
            result.splice(&Tokens::literal(">"));
            result
        }
        _ => result_type(method.ret, inferred)?,
    };
    let result = annotation.map_or(result, |a| Tokens::capture(a, src));
    if children.next().is_some() || params.kind() != K::Params || expr.is_token() {
        return None;
    }
    let mut parameters = params.children().filter(|n| n.kind() == K::ClosureParam);
    let mut arguments = Tokens::default();
    let mut given = Tokens::default();
    let mut inputs_named = Vec::new();
    let mut params_by_decl = Vec::new();
    for input in taken {
        let p = parameters.next()?;
        let name = p
            .child(K::IdentPat)
            .and_then(|n| n.child(K::Ident))
            .or_else(|| p.child(K::WildPat)?.child(K::Underscore))?;
        let ty = if p.child(K::Colon).is_some() {
            Tokens::capture(p.children().last()?, src)
        } else if p.span() == name.span() {
            if own.names.is_empty() {
                signature_type(input.ty)?
            } else {
                let declared = def.parsed.tree.node(input.decl).parent()?;
                let written = declared.children().find(|n| n.kind().is_type_node())?;
                restate(needs::mode_of(written)?.1, &[])?
            }
        } else {
            return None;
        };
        inputs_named.push(name.text(src));
        let arg = if name.kind() == K::Underscore {
            let ignored = format!("_{prefix}Ignored{}", name.index() - closure.index());
            Tokens::invented(ignored, name, src)
        } else {
            Tokens::capture(name, src)
        };
        let mode = match input.mode {
            Mode::Val => Tokens::default(),
            Mode::Mut => Tokens::literal("&mut"),
            Mode::Shr => Tokens::literal("&"),
        };
        arguments.splice(&quote!("," [arg] ":" [mode] [ty]));
        // a name of the program's is the borrow, and is passed on as it is
        let again = match name.kind() {
            K::Underscore => quote!([mode]),
            _ => Tokens::default(),
        };
        given.splice(&quote!([again] [arg] ","));
        params_by_decl.push((input.decl, arg));
    }
    if parameters.next().is_some() {
        return None;
    }
    let inside = closure.index()..closure.end_index();
    let tree = &file.parsed.tree;
    if inside
        .clone()
        .any(|i| matches!(tree.node(i).kind(), K::SelfUpper | K::Move))
    {
        return None;
    }
    if constants::holds(round, owner, closure) {
        return None;
    }
    let uses = &resolved.files[file_id.0 as usize].uses;
    let outer = (uses.within(inside.clone()).iter())
        .filter_map(|u| match u.def {
            Def::Local(l)
                if l.kind != proverb_resolve::LocalKind::Generic
                    && !inside.contains(&l.decl)
                    && !parameters::is_key(tree, l.decl) =>
            {
                Some((u.at, l.decl))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let entries = captures::resolve(
        closure,
        &file.text,
        |name| {
            let (_, decl) = outer
                .iter()
                .find(|(at, _)| *at < params.index() && tree.node(*at).text(&file.text) == name)?;
            Some((*decl, enclosing.locals.get(decl)?.mutable))
        },
        |name| inputs_named.contains(&name),
        outer.iter().copied(),
    )
    .ok()?;
    let mut init = Tokens::default();
    let mut fields = Tokens::default();
    // What a captured value and a parameter are in the function of the logic
    // that says what the closure answers. An open body names only what every
    // caller sees (`logic.fn.open`).
    let itself = Tokens::invented(format!("_{prefix}Closure"), closure, src);
    let mut named = HashMap::new();
    let shown = Tokens::literal(if answer.is_some() { "pub" } else { "" });
    let mut bindings = Tokens::default();
    let mut state = std::collections::HashSet::new();
    let mut copy = true;
    // A closure that is called once takes itself apart.
    let once = method.receiver?.0 == Mode::Val;
    let mut parts = Tokens::default();
    let mut held_types = Vec::new();
    let mut linear = false;
    let mut loans = Loans::default();
    let facts = facts::all(resolved, file_id, view, enclosing, &entries).ok()?;
    let mentioned = |local| facts.iter().any(|fact| fact.mentions(local));
    let lent = borrows && facts::about_loans(&facts, &entries);
    // Facts about owned captures are proofs in the record. The body takes
    // them, and the captures that they are about, as parameters.
    let mut kept = Vec::new();
    let mut borrowed_whole = false;
    let declared = proverb_types::Scope {
        generics: scope.params,
        ..proverb_types::Scope::of(owner)
    };
    let mut needs = Vec::new();
    // the entries that name a permission of the method itself
    let mut repeated = HashMap::new();
    for need in needs::of(closure, enclosing)? {
        let at = need.written;
        let of_method = needs::repeated(&view, method, inputs, &own.keys, need.mode, need.ty);
        if let Some(entry) = of_method.filter(|_| !borrows) {
            if let Some(name) = need.name() {
                let mutable = Tokens::literal(if need.mutable() { "mut" } else { "" });
                repeated.insert(entry, quote!([mutable] [Tokens::capture(name, src)] ":"));
            }
            continue;
        }
        indices.spell(&view, need.ty, scope.params, site, at, Place::Field)?;
        // as it is written, but a key has its name in the generated items
        let ty = Tokens::capture_with(at, src, |at| {
            let key = view.kind(*enclosing.exprs.get(&at)?);
            let Kind::ScopedIndex(key, _) = key else {
                return None;
            };
            Some(quote!([indices.named.get(&key)?.name]))
        });
        needs.push((need, ty));
    }
    if borrows {
        // The call that passes the closure lends it what it needs, as if it
        // were listed by type (`fn.closure.needs.lent`).
        for (need, ty) in &needs {
            let (mode, group) = match need.mode {
                Mode::Shr => (captures::Mode::Shared, &mut loans.shared),
                Mode::Mut => (captures::Mode::Exclusive, &mut loans.exclusive),
                Mode::Val => return None,
            };
            let at = need.written.index() - closure.index();
            let (name, star) = match need.name() {
                Some(name) => (Tokens::capture(name, src), Tokens::literal("*")),
                None => {
                    let name = format!("_{prefix}Held{at}");
                    let name = Tokens::invented(name, need.written, src);
                    (name, Tokens::default())
                }
            };
            group.0.push(Loan {
                name,
                star,
                place: held(need.written, mode, src),
                ty: quote!([ty]),
                proof: false,
            });
        }
    }
    for entry in entries {
        let borrowed = matches!(
            entry.mode,
            captures::Mode::Shared | captures::Mode::Exclusive
        );
        if let Some(fact) = facts.iter().find(|fact| fact.token == entry.token) {
            if borrowed {
                return None;
            }
            let name = fact.name(closure, src, &prefix);
            let ty = fact.ty(src, |at, _| Some(capture_name(at, src, &prefix)));
            let place = fact.value(src);
            if lent {
                let proof = true;
                loans.shared.0.push(Loan {
                    name,
                    star: Tokens::default(),
                    place,
                    ty,
                    proof,
                });
            } else {
                fields.splice(&quote!([name] ":" [ty] ","));
                init.splice(&quote!([name] ":" [place] ","));
                kept.push((name, Tokens::default(), ty));
            }
            continue;
        }
        let Some(declaration) = entry.declaration else {
            // An entry by type is a capture without a name.
            let written = tree.node(entry.token);
            let ty = *enclosing.exprs.get(&entry.token)?;
            let at = entry.token - closure.index();
            let spelled = indices.spell(&view, ty, scope.params, site, written, Place::Field)?;
            let value = held(written, entry.mode, src);
            if borrowed {
                if !borrows {
                    return None;
                }
                let group = match entry.mode {
                    captures::Mode::Exclusive => &mut loans.exclusive,
                    _ => &mut loans.shared,
                };
                group.0.push(Loan {
                    name: Tokens::invented(format!("_{prefix}Held{at}"), written, src),
                    star: Tokens::default(),
                    place: value,
                    ty: spelled,
                    proof: false,
                });
                continue;
            }
            copy &= proverb_types::is_copy(view, sigs, declared, ty);
            held_types.push(ty);
            let field = Tokens::invented(format!("_{prefix}Held{at}"), written, src);
            fields.splice(&quote!([field] ":" [spelled] ","));
            init.splice(&quote!([field] ":" [value] ","));
            if once {
                parts.splice(&quote!([field] ","));
            } else {
                bindings.splice(&quote!("let" [field] "= &self." [field] ";"));
            }
            continue;
        };
        let local = enclosing.locals.get(&declaration)?;
        // The place of a captured copy that a fact about a borrowed place
        // names stands beside that place.
        let beside = lent && !borrowed && mentioned(declaration);
        if beside
            && (entry.mode != captures::Mode::Owned
                || !proverb_types::is_copy(view, sigs, declared, local.ty))
        {
            return None;
        }
        if (borrowed && borrows) || beside {
            let token = tree.node(entry.token);
            let name = capture_name(token, src, &prefix);
            let exclusive = entry.mode == captures::Mode::Exclusive;
            let ty = indices.spell(&view, local.ty, scope.params, site, token, Place::Field)?;
            let star = star(token);
            let place = quote!([star][Tokens::capture(token, src)]);
            let (group, place) = if exclusive {
                (&mut loans.exclusive, quote!("&mut"[place]))
            } else {
                (&mut loans.shared, quote!("&"[place]))
            };
            let proof = false;
            group.0.push(Loan {
                name,
                star,
                place,
                ty,
                proof,
            });
            continue;
        }
        if entry.mode != captures::Mode::Owned
            && !(entry.mode == captures::Mode::MutableOwned && method.receiver?.0 != Mode::Shr)
        {
            return None;
        }
        if local.mode != Mode::Val {
            return None;
        }
        let token = tree.node(entry.token);
        let value = Tokens::capture(token, src);
        let field = capture_name(token, src, &prefix);
        let t = indices.spell(&view, local.ty, scope.params, site, token, Place::Field)?;
        let field_copy = proverb_types::is_copy(view, sigs, declared, local.ty);
        copy &= field_copy;
        held_types.push(local.ty);
        linear |= local.opaque_linear;
        fields.splice(&quote!([shown] [field] ":" [t] ","));
        init.splice(&quote!([field] ":" [value] ","));
        named.insert(declaration, quote!([itself] "." [field]));
        if mentioned(declaration) {
            let borrow = match (field_copy, method.receiver?.0) {
                (true, _) => Tokens::default(),
                (false, Mode::Shr | Mode::Mut) => quote!("&"),
                (false, Mode::Val) => return None,
            };
            borrowed_whole |= !field_copy;
            kept.push((field, borrow, t));
        } else if once {
            let mutable = entry.mode == captures::Mode::MutableOwned;
            let mutable = Tokens::literal(if mutable { "mut" } else { "" });
            parts.splice(&quote!([field] ":" [mutable] [field] ","));
        } else if entry.mode == captures::Mode::MutableOwned {
            state.extend(
                outer
                    .iter()
                    .filter(|(_, decl)| *decl == declaration)
                    .map(|(at, _)| *at),
            );
        } else if field_copy {
            bindings.splice(&quote!("let" [field] "= self." [field] ";"));
        } else {
            bindings.splice(&quote!("let" [field] "= &self." [field] ";"));
        }
    }
    let record = Tokens::invented(&prefix, closure, src);
    if !parts.is_empty() {
        let rest = Tokens::literal(if kept.is_empty() { "" } else { ".." });
        bindings = quote!("let" [record] "{" [parts] [rest] "} = self;");
    }
    let ending = proverb_types::ending(view, sigs, owner, &held_types);
    let apply = Tokens::ident(&method.name);
    let body = Tokens::capture_with(expr, src, |at| {
        if state.contains(&at) {
            let field = capture_name(tree.node(at), src, &prefix);
            return Some(quote!("self."[field]));
        }
        (tree.node(at).kind() == K::SelfLower && outer.iter().any(|&(i, _)| i == at))
            .then(|| capture_name(tree.node(at), src, &prefix))
    });
    let (mut body, mut result) = (body, result);
    let restated = |part: Node<'_>| restate(part, &params_by_decl);
    let mut said = Tokens::default();
    if let Some(answer) = answer {
        if borrows || !logic::agrees(method, answer, declaration, def_src) {
            return None;
        }
        let written = def.parsed.tree.node(answer.node).child(K::Params)?;
        let mut written = (written.children()).filter(|p| p.kind() == K::Param);
        let names = std::iter::once(&itself).chain(params_by_decl.iter().map(|(_, arg)| arg));
        let mut takes = Tokens::default();
        for name in names {
            let ty = written
                .next()?
                .children()
                .find(|n| n.kind().is_type_node())?;
            takes.splice(&quote!([name] ":" [restated(ty)?] ","));
        }
        for (p, (_, arg)) in (params.children())
            .filter(|n| n.kind() == K::ClosureParam)
            .zip(&params_by_decl)
        {
            if let Some(name) = p.child(K::IdentPat).and_then(|n| n.child(K::Ident)) {
                named.insert(name.index(), quote!([arg]));
            }
        }
        let context = logic::Context {
            site,
            sigs,
            body: enclosing,
            view,
            src,
            generics: scope.params,
        };
        let proposition = context.proposition(expr, &named).ok()?;
        let name = Tokens::ident(&answer.name);
        said = quote!("open logic fn" [name] "(" [takes] ") -> Prop {" [proposition] "}");
        result = quote!("(" [outcome] ":" [result] ")");
        // Only a branch of the program learns what a `matches!` says.
        if inside
            .clone()
            .any(|i| tree.node(i).kind() == K::MatchesExpr)
        {
            body = quote!("if (" [body] ") { true } else { false }");
        }
    }
    // What the closure needs goes through associated types of the trait.
    // The accepting bound can fix one. Never grant a permission here:
    // ordinary checking must still prove the implementation and every call
    // against the generated contract.
    let (members, taken) = needs::members(&view, bound.interface, method);
    let mut values = Vec::new();
    for member in &members {
        let of_mode = |mode| members.iter().filter(move |m| m.mode == mode).count();
        let entries = needs.iter().filter(|(need, _)| need.mode == member.mode);
        let entries = entries.map(|(_, ty)| quote!([ty])).collect::<Vec<_>>();
        if !entries.is_empty() && of_mode(member.mode) > 1 {
            return None;
        }
        let name = Tokens::capture(def.parsed.tree.node(member.token), def_src);
        let fixed = callee.equalities.iter().find(|eq| {
            let Kind::Associated(owner, m, args, _) = view.kind(eq.projection) else {
                return false;
            };
            owner == bound.interface
                && m == member.token
                && view.list(args).first() == Some(&param.ty)
        });
        let value = if let Some(eq) = fixed {
            let ty = match view.kind(eq.value) {
                Kind::Param(i) => *call.arguments.get(i as usize)?,
                _ => eq.value,
            };
            input_type(&view, ty, scope.params, site)?
        } else {
            one_or_tuple(entries)
        };
        associated.splice(&quote!("type" [name] "=" [value] ";"));
        values.push(value);
    }
    if !borrows && (needs.iter()).any(|(need, _)| members.iter().all(|m| m.mode != need.mode)) {
        return None;
    }
    // The method states the types themselves, whose parts a call finds.
    let mut contract = Tokens::default();
    let mut entries = Tokens::default();
    for entry in contract_entries(declaration, K::Needs) {
        let Some(&at) = taken.get(&entry.index()) else {
            entries.splice(&quote!([restated(entry)?] ","));
            continue;
        };
        // Without a name, a tuple's parts would be entries of their own.
        let name = match entry.child(K::Ident) {
            Some(name) => Tokens::capture(name, def_src),
            None => Tokens::invented(format!("_{prefix}Needs{at}"), closure, src),
        };
        entries.splice(&quote!([name] ":"));
        entries.splice(&quote!([mode_tokens(members[at].mode)] [values[at]] ","));
    }
    if !entries.is_empty() {
        contract.splice(&quote!("needs(" [entries] ")"));
    }
    if let Some(gives) = declaration.child(K::Gives) {
        contract.splice(&restated(gives)?);
    }
    let derive = if copy {
        quote!("#[derive(Copy)]")
    } else if linear || ending == Ending::Linear {
        quote!("#[derive(!Discard)]")
    } else if ending == Ending::Called {
        quote!("#[derive(Drop)]")
    } else {
        Tokens::default()
    };
    // Only a captured value or an input determines an index at a use.
    if indices.named.values().any(|i| !i.fixed) {
        return None;
    }
    let mut code = vec![
        &fields,
        &bindings,
        &body,
        &said,
        &arguments,
        &result,
        &contract,
        &associated,
        &generics,
    ];
    let borrowed = loans.shared.0.iter().chain(&loans.exclusive.0);
    code.extend(borrowed.map(|loan| &loan.ty));
    let mut scope = scope.mentioned(&code);
    let held = indices.named.values().any(|i| i.held);
    if held {
        let mut args = Tokens::default();
        args.splice(&scope.names);
        for index in indices.named.values().filter(|i| i.held) {
            let ty = path(index.of)?;
            scope.formals.splice(&quote!([index.name] ":" [ty] ","));
            args.splice(&quote!([index.name] ","));
        }
        scope.declarations = quote!("<" [scope.formals] ">");
        scope.arguments = quote!("<" [args] ">");
    }
    // The implementation holds for every index that only its inputs have.
    let mut implementation = quote!([scope.declarations]);
    let mut free = Tokens::default();
    if indices.named.values().any(|i| !i.held) {
        let mut formals = Tokens::default();
        for index in indices.named.values().filter(|i| !i.held) {
            let ty = path(index.of)?;
            formals.splice(&quote!([index.name] ":" [ty] ","));
        }
        implementation = quote!("<" [scope.formals] [formals] ">");
        free = quote!("<" [formals] ">");
    }
    let mut own_names = Tokens::default();
    if !own.names.is_empty() {
        let mut formals = Tokens::default();
        for index in indices.named.values().filter(|i| !i.held) {
            let ty = path(index.of)?;
            formals.splice(&quote!([index.name] ":" [ty] ","));
            own_names.splice(&quote!([index.name] ","));
        }
        for name in &own.names {
            own_names.splice(&quote!([name] ","));
        }
        free = quote!("<" [formals] [own_formals] ">");
        own_names = quote!("<" [own_names] ">");
        own_formals = quote!("<" [own_formals] ">");
    }
    let mut inherent = Tokens::default();
    let mut code = quote!([bindings][body]);
    let mut lent_arguments = Tokens::default();
    // the parameters that the body takes besides its arguments
    let mut each = Tokens::default();
    let mut passes = Tokens::default();
    let mut apart = false;
    if !facts.is_empty() && !lent {
        // reading the record's parts after it moved needs a copy
        if method.receiver?.0 == Mode::Val && !copy {
            return None;
        }
        apart = true;
        for (name, borrow, ty) in &kept {
            each.splice(&quote!("," [name] ":" [borrow] [ty]));
            passes.splice(&quote!([borrow] "self." [name] ","));
        }
    }
    if borrows {
        let Loans { shared, exclusive } = &loans;
        associated
            .splice(&quote!("type Shared =" [shared.ty()] "; type Excl =" [exclusive.ty()] ";"));
        let made = |part: &str| Tokens::invented(format!("_{prefix}{part}"), closure, src);
        let places = [
            (shared, quote!("&"), made("Shared")),
            (exclusive, quote!("&mut"), made("Excl")),
        ];
        let mut takes = Tokens::default();
        for (group, mode, all) in &places {
            let one = match group.0.as_slice() {
                [loan] => &loan.name,
                _ => all,
            };
            takes.splice(&quote!("," [one] ":" [mode] [group.ty()]));
            for (i, loan) in group.0.iter().enumerate() {
                let mode = match loan.proof {
                    true => Tokens::default(),
                    false => quote!([mode]),
                };
                each.splice(&quote!("," [loan.name] ":" [mode] [loan.ty]));
                let part = if group.0.len() == 1 {
                    quote!([loan.star][one])
                } else {
                    quote!([one] "." [Tokens::index(i)])
                };
                passes.splice(&quote!([mode] [part] ","));
            }
        }
        // Each capture is a parameter of its own where the body stands, so
        // that a borrowed permission is found there as in any function.
        apart |= shared.0.len().max(exclusive.0.len()) > 1;
        lent_arguments = takes;
    }
    // The body has the entries by their names and no others. The method has
    // them as one type, in which a call finds each.
    let mut stated = Tokens::default();
    if !borrows && !(needs.is_empty() && repeated.is_empty()) {
        apart = true;
        let mut entries = Tokens::default();
        for entry in contract_entries(declaration, K::Needs) {
            if let Some(name) = repeated.get(&entry.index()) {
                let written = entry.children().find(|n| n.kind().is_type_node())?;
                entries.splice(&quote!([name] [restated(written)?] ","));
            } else if !taken.contains_key(&entry.index()) {
                entries.splice(&quote!([restated(entry)?] ","));
            }
        }
        for (need, ty) in &needs {
            if let Some(name) = need.name() {
                let mutable = Tokens::literal(if need.mutable() { "mut" } else { "" });
                entries.splice(&quote!([mutable] [Tokens::capture(name, src)] ":"));
            }
            entries.splice(&quote!([mode_tokens(need.mode)] [ty] ","));
        }
        stated = quote!("needs(" [entries] ")");
        if let Some(gives) = declaration.child(K::Gives) {
            stated.splice(&restated(gives)?);
        }
    }
    if apart {
        let run = Tokens::invented(format!("{prefix}Run"), closure, src);
        // The body reads a capture that it also takes as a parameter only
        // as shared, and so the whole record.
        let receiver = match (borrowed_whole, state.is_empty()) {
            (false, _) => quote!([receiver]),
            (true, true) => quote!("&self"),
            (true, false) => return None,
        };
        inherent = quote!("impl" [scope.declarations] [record] [scope.arguments] "{ fn" [run]
            [free] "(" [receiver] [each] [arguments] ") ->" [result] [stated] "{" [code] "} }");
        code = quote!("self." [run] [own_names] "(" [passes] [given] ")");
    }
    lent_arguments.splice(&arguments);
    let arguments = lent_arguments;
    let decl = quote!([derive] "struct" [record] [scope.declarations] "{" [fields] "} impl" [implementation] [interface] [generics] "for" [record] [scope.arguments]
        "{" [associated] [said] "fn" [apply] [own_formals] "(" [receiver] [arguments] ") ->" [result] [contract] "{" [code] "} }" [inherent]);
    let mut value = quote!([record] "{" [init] "}");
    // Where the closure's list names every key of the type, so can its value.
    let keys = needs.iter().flat_map(|(need, _)| {
        let tokens = need.written.index()..need.written.end_index();
        tokens.filter_map(|at| match view.kind(*enclosing.exprs.get(&at)?) {
            Kind::ScopedIndex(key, _) if tree.node(at).is_token() => Some((key, at)),
            _ => None,
        })
    });
    let keys = keys.collect::<HashMap<_, _>>();
    let named = |(key, _): (&u32, &Index)| Some(Tokens::capture(tree.node(*keys.get(key)?), src));
    let held_keys = indices.named.iter().filter(|(_, i)| i.held).map(named);
    if held && let Some(names) = held_keys.collect::<Option<Vec<_>>>() {
        let mut args = Tokens::default();
        args.splice(&scope.names);
        for name in names {
            args.splice(&quote!([name] ","));
        }
        value = quote!("{let callback:" [record] "<" [args] "> =" [value] ";callback}");
    }
    if !scope.names.is_empty() && !held {
        value = quote!("{let callback:" [record] [scope.arguments] "=" [value] ";callback}");
    }
    if borrows {
        let (shared, exclusive) = (loans.shared.argument(), loans.exclusive.argument());
        value = quote!([value] "," [shared] "," [exclusive]);
    }
    let qualified =
        quote!("<" [record] [scope.arguments] "as" [interface] [generics] ">::" [apply]);
    let mode = match method.receiver?.0 {
        Mode::Val => Tokens::default(),
        Mode::Shr => quote!("&"),
        Mode::Mut => quote!("&mut"),
    };
    Some(Callback {
        edit: (closure.index(), value, decl),
        qualified,
        mode,
    })
}

// A pointer has no environment or contract. Emit a private function
// and let the existing function-address checks validate its signature.
fn pointer(round: Round<'_>, owner: &FnSig, body: &Body, c: Node<'_>) -> Option<Edit> {
    let Round {
        resolved: r,
        checked,
        names,
        ..
    } = round;
    let view = View {
        global: &checked.sigs.interner,
        local: &body.local,
    };
    let Kind::FnPtr(inputs, result, false) = view.kind(*body.exprs.get(&c.index())?) else {
        return None;
    };
    if c.child(K::CaptureList)
        .is_some_and(|l| l.child(K::Capture).is_some())
    {
        return None;
    }
    if constants::holds(round, owner, c) {
        return None;
    }
    let file = r.world.file(owner.file);
    let src = &file.input(owner.file);
    let prefix = names.fresh("ProverbPointer", owner, c.index());
    let name = Tokens::invented(&prefix, c, src);
    let params = c.child(K::Params)?;
    let mut actual = params.children().filter(|p| p.kind() == K::ClosureParam);
    let mut args = Tokens::default();
    let site = Site {
        resolved: r,
        file: owner.file,
    };
    for (i, &ty) in view.list(inputs).iter().enumerate() {
        let p = actual.next()?;
        let id = if let Some(n) = p.child(K::IdentPat) {
            Tokens::capture(n, src)
        } else {
            Tokens::invented(format!("_{prefix}Arg{i}"), p.child(K::WildPat)?, src)
        };
        let ty = if p.child(K::Colon).is_some() {
            Tokens::capture(p.children().last()?, src)
        } else {
            input_type(&view, ty, &owner.generics, site)?
        };
        args.splice(&quote!([id] ":" [ty] ","));
    }
    if actual.next().is_some() {
        return None;
    }
    let ty = if let Some(arrow) = c.child(K::Arrow) {
        Tokens::capture(c.children().find(|n| n.index() > arrow.index())?, src)
    } else {
        input_type(&view, result, &owner.generics, site)?
    };
    let expr = Tokens::capture(c.children().last()?, src);
    let scope = Binders::of(owner, r, &checked.sigs);
    let decl = quote!("fn" [name][scope.declarations] "(" [args] ") ->" [ty] "{" [expr] "}");
    // The expected pointer type instantiates generic function items.
    Some((c.index(), name, decl))
}

/// The part of the package that one round of expansion is about.
#[derive(Clone, Copy)]
pub(super) struct Scope<'a> {
    /// Each file with a callback, and maybe others.
    pub(super) files: &'a [FileId],
    /// The functions of these files.
    pub(super) functions: &'a [FnId],
    /// Where some of them have items that an expansion may write again.
    pub(super) left: &'a [(FileId, &'a [Span])],
    pub(super) threads: usize,
}

/// What one round of expansion reads: a resolution of the package and a check
/// of the bodies it needs.
#[derive(Clone, Copy)]
pub(super) struct Round<'a> {
    pub(super) scope: Scope<'a>,
    pub(super) resolved: &'a Resolved,
    pub(super) checked: &'a Selected,
    pub(super) names: &'a Names<'a>,
}

/// What every generated name begins with. The parameters and bindings of
/// generated functions have `_` before it.
const GENERATED: [&str; 6] = [
    "ProverbBorrow",
    "ProverbCallback",
    "ProverbConstant",
    "ProverbFn",
    "ProverbLocal",
    "ProverbPointer",
];

/// Whether a type has a generated name, where no source crowds them.
pub(crate) fn is_generated(name: &str) -> bool {
    GENERATED.iter().any(|kind| name.starts_with(kind))
}

/// Whether a source writes something that a generated name has to avoid.
/// Such a name depends on everything in its package.
pub(super) fn crowds(text: &str) -> bool {
    generated(text).next().is_some()
}

/// The generated names in a piece of expanded text, in order.
pub(super) fn generated(text: &str) -> impl Iterator<Item = &str> {
    text.match_indices(Invented::MARK).filter_map(|(at, _)| {
        let name = &text[at..];
        GENERATED.iter().find(|kind| name.starts_with(**kind))?;
        let end = name.find(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        Some(&name[..end.unwrap_or(name.len())])
    })
}

/// Names for generated items, `kind` with the function that writes the
/// callback and the callback's place in it. An edit of one declaration
/// leaves the names that belong to every other one as they were.
pub(super) struct Names<'a> {
    resolved: &'a Resolved,
    sigs: &'a Sigs,
    /// The functions of the files with callbacks, by file and node.
    functions: Vec<(FileId, u32, &'a FnSig)>,
    /// The words of the package that a new name could repeat, by how they
    /// begin: those that a program or an earlier round wrote.
    taken: HashMap<&'a str, Vec<&'a str>>,
}

impl<'a> Names<'a> {
    pub(super) fn new(resolved: &'a Resolved, scope: Scope<'_>, sigs: &'a Sigs) -> Self {
        let file = |id: FileId| resolved.world.file(id);
        let files = scope.files.iter().copied();
        let files: HashSet<_> = files
            .filter(|&id| file(id).parsed.tree.has_callbacks())
            .collect();
        let functions = scope.functions.iter().map(|id| signature(sigs, *id));
        let mut functions = functions
            .filter(|f| files.contains(&f.file))
            .map(|f| (f.file, f.node, f))
            .collect::<Vec<_>>();
        functions.sort_unstable_by_key(|&(file, node, _)| (file, node));
        let words = proverb_resolve::in_parallel(scope.files.len(), scope.threads, |i| {
            let id = scope.files[i];
            let text = file(id).text.as_str();
            let left = scope.left.iter().find(|(file, _)| *file == id);
            let left = left.map_or(&[][..], |&(_, left)| left);
            let starts = [0].into_iter().chain(left.iter().map(|s| s.end as usize));
            let ends = left.iter().map(|s| s.start as usize).chain([text.len()]);
            let parts = starts.zip(ends).map(|(start, end)| &text[start..end]);
            let words = parts.flat_map(Invented::words).filter(|w| is_generated(w));
            words.collect::<Vec<_>>()
        });
        let mut taken: HashMap<_, Vec<_>> = HashMap::new();
        for word in words.into_iter().flatten() {
            taken.entry(beginning(word)).or_default().push(word);
        }
        Self {
            resolved,
            sigs,
            functions,
            taken,
        }
    }

    /// The name for what stands at the node `at` of the function's file. No
    /// word of the package begins with it.
    fn fresh(&self, kind: &str, f: &FnSig, at: u32) -> String {
        unused(&self.taken, format!("{kind}{}", self.site(f, at)))
    }

    /// A node of a function, by its place among those of its kind, which an
    /// edit of the rest of the function leaves as it is. No two places of a
    /// package have the same, and none begins with that of another: a name
    /// has its length before it.
    fn site(&self, f: &FnSig, at: u32) -> String {
        let owner = self.owner(f);
        let tree = &self.resolved.world.file(f.file).parsed.tree;
        let kind = tree.node(at).kind();
        let before = tree.node(f.node).subtree();
        let before = before.take_while(|n| n.index() < at);
        let nth = before.filter(|n| n.kind() == kind).count();
        let (file, kind, len) = (f.file.0, kind as u16, f.name.len());
        format!("{file}_{owner}_{kind}_{nth}_{len}{}", f.name)
    }

    /// What tells a function from the others of its name in the file: what
    /// it is a member of, and its place among equals.
    fn owner(&self, f: &FnSig) -> String {
        let head = |f: &FnSig| {
            let (id, node) = match (f.owner, f.trait_owner) {
                (Some(id), _) => {
                    let owner = &self.sigs.impls[id.0 as usize];
                    (owner.file, owner.node)
                }
                (None, Some(id)) => {
                    let owner = self.resolved.world.item(id);
                    (owner.file, owner.node)
                }
                (None, None) => return String::new(),
            };
            let file = self.resolved.world.file(id);
            let head = proverb_syntax::identity::head(file.parsed.tree.node(node), &file.text);
            blake3::hash(head.as_bytes()).to_hex()[..8].to_owned()
        };
        let own = head(f);
        let start = self.functions.partition_point(|&(file, ..)| file < f.file);
        let before = self.functions[start..].iter();
        let before = before.take_while(|&&(file, node, _)| (file, node) < (f.file, f.node));
        let equal = before.filter(|(.., g)| g.name == f.name && head(g) == own);
        format!("{own}_{}", equal.count())
    }
}

/// How a generated name begins, up to the number of its file.
fn beginning(name: &str) -> &str {
    name.split_once('_')
        .map_or(name, |(beginning, _)| beginning)
}

/// `name`, or one like it that none of the words begins with.
fn unused(words: &HashMap<&str, Vec<&str>>, mut name: String) -> String {
    // A word that begins with the name also has what comes before its `_`.
    let words = words.get(beginning(&name)).map_or(&[][..], Vec::as_slice);
    while words.iter().any(|word| word.starts_with(&name)) {
        name.push('_');
    }
    name
}

/// Each checked body with its signature.
fn bodies(checked: &Selected) -> impl Iterator<Item = (FnId, &FnSig, &Body)> {
    let bodies = checked.bodies();
    bodies.map(|(id, body)| (id, signature(&checked.sigs, id), body))
}

/// The functions of the files from `first` on.
pub(super) fn functions(sigs: &Sigs, first: usize) -> Vec<FnId> {
    let functions = sigs.fns.beside_image();
    let functions = functions.filter(|(_, f)| f.file.0 as usize >= first);
    functions.map(|(id, _)| id).collect()
}

/// The functions whose checked bodies `validate` and `lower` read: those
/// that write a callback or its type, those that name a function declaring
/// one, and those that take a callback, which `validate` reads once. Every
/// other body waits for the ordinary check of the expanded package.
pub(super) fn readers(resolved: &Resolved, scope: Scope<'_>, sigs: &Sigs) -> Vec<FnId> {
    let mut functions: HashMap<FileId, Vec<(usize, FnId)>> = HashMap::new();
    for (at, &id) in scope.functions.iter().enumerate() {
        let f = signature(sigs, id);
        if !f.logic && !f.erase {
            functions.entry(f.file).or_default().push((at, id));
        }
    }
    let functions = |file: FileId| {
        let functions = functions.get(&file).into_iter().flatten();
        functions.map(|&(at, id)| (at, id, signature(sigs, id)))
    };
    let tree = |file: FileId| &resolved.world.file(file).parsed.tree;
    let file = |i: usize| scope.files[i];
    let declares = proverb_resolve::in_parallel(scope.files.len(), scope.threads, |i| {
        let tree = tree(file(i));
        let declares = |f: &FnSig| {
            f.owner.is_none()
                && f.trait_owner.is_none()
                && tree.node(f.node).child(K::Params).is_some_and(|ps| {
                    ps.children()
                        .any(|p| p.kind() == K::Param && p.child(K::ClosureType).is_some())
                })
        };
        let functions = functions(file(i)).filter(|(_, _, f)| declares(f));
        functions
            .map(|(_, _, f)| (f.file, f.node))
            .collect::<Vec<_>>()
    });
    let declares: HashSet<_> = declares.concat().into_iter().collect();
    let read = proverb_resolve::in_parallel(scope.files.len(), scope.threads, |i| {
        let (file, tree) = (file(i), tree(file(i)));
        // where the file writes a callback or names such a function, in order
        let mut sites = Vec::new();
        if tree.has_callbacks() {
            sites.extend(tree.root().callbacks().map(|n| n.index()));
        }
        if !declares.is_empty() {
            let uses = &resolved.files[file.0 as usize].uses;
            sites.extend(uses.iter().filter_map(|u| {
                let Def::Item(id) = u.def else { return None };
                let item = resolved.world.item(id);
                declares.contains(&(item.file, item.node)).then_some(u.at)
            }));
            sites.sort_unstable();
        }
        let reads = |f: &FnSig| {
            let next = sites.partition_point(|&at| at < f.node);
            (sites.get(next)).is_some_and(|&at| at < tree.node(f.node).end_index())
        };
        let functions = functions(file).filter(|(_, _, f)| reads(f));
        functions.map(|(at, id, _)| (at, id)).collect::<Vec<_>>()
    });
    let mut read = read.concat();
    read.sort_unstable_by_key(|&(at, _)| at);
    read.into_iter().map(|(_, id)| id).collect()
}

/// Rewrite the callbacks that one check has typed, and report whether any
/// file changed. A function's callbacks are rewritten in steps, each after
/// a check of the step before: pointers, then callbacks bound by a `let`,
/// then closure-typed parameters, then the rest.
/// Every function takes its next step in every round, unless that step
/// reads a function that the round also changes.
pub(super) fn lower(
    round: Round<'_>,
    files: &mut [Arc<FileInput>],
    wrappers: &mut [crate::testing::FileWrappers],
    trace: &mut super::expansion::Trace,
) -> bool {
    let Round {
        scope,
        resolved,
        checked,
        ..
    } = round;
    let start = resolved.world.files.len() - files.len();
    let slot = |file: FileId| file.0 as usize - start;
    let readers = bodies(checked)
        .filter(|(_, f, _)| f.file.0 as usize >= start && !f.logic && !f.erase)
        .collect::<Vec<_>>();
    // Each function finds its own edits, whatever the others do.
    let each = |step: &(dyn Fn(FnId, &FnSig, &Body) -> Vec<Edit> + Sync)| {
        let found = proverb_resolve::in_parallel(readers.len(), scope.threads, |i| {
            let (id, f, body) = readers[i];
            step(id, f, body)
        });
        let files = readers.iter().map(|&(id, f, _)| (id, slot(f.file)));
        files.zip(found).filter(|(_, edits)| !edits.is_empty())
    };
    let mut edits: Vec<Vec<Edit>> = (0..files.len()).map(|_| Vec::new()).collect();
    let mut busy = HashSet::new();
    let first = each(&|_, f, body| {
        // What its closures use of its blocks has to be there before them.
        if let Some(edit) = constants::lower(round, f) {
            return vec![edit];
        }
        let tree = &resolved.world.file(f.file).parsed.tree;
        let pointers = body.exprs.keys().filter_map(|&i| {
            let c = tree.node(i);
            (c.kind() == K::ClosureExpr).then(|| pointer(round, f, body, c))?
        });
        let mut edits: Vec<Edit> = pointers.collect();
        // A binding can be passed to several immediate callbacks. Lower it
        // before erasing their closure types, so each use can reborrow it.
        if edits.is_empty() {
            edits.extend(local::lower(round, f, body));
        }
        edits
    });
    for ((id, slot), found) in first {
        busy.insert(id);
        edits[slot].extend(found);
    }
    // Functions that take a closure and don't have their interface yet. One
    // without a body, in a trait or a specification, changes as well.
    let mut pending = HashSet::new();
    for &id in scope.functions {
        let f = signature(&checked.sigs, id);
        if f.logic || f.erase || !parameters::declares(resolved, f) {
            continue;
        }
        if busy.contains(&id) {
            pending.insert(id);
            continue;
        }
        if let Some(edit) = parameters::lower(round, f) {
            edits[slot(f.file)].push(edit);
            pending.insert(id);
        }
        busy.insert(id);
    }
    let last = each(&|id, f, body| {
        let mut edits: Vec<Edit> = Vec::new();
        // The closures of a function wait until all that it calls are ready.
        // Their names then do not depend on what was expanded before.
        if busy.contains(&id) || body.calls.values().any(|c| pending.contains(&c.function)) {
            return edits;
        }
        let file = resolved.world.file(f.file);
        let mut calls = body.calls.iter().collect::<Vec<_>>();
        calls.sort_by_key(|(at, _)| **at);
        for (_, call) in calls {
            for &(pos, at, _) in &call.callback_inputs {
                if !edits.iter().any(|edit| edit.0 == at)
                    && let Some(callback) =
                        callback(round, f, body, call, pos, file.parsed.tree.node(at))
                {
                    edits.push(callback.edit);
                }
            }
        }
        edits
    });
    for ((_, slot), found) in last {
        edits[slot].extend(found);
    }
    let mut wrappers = wrappers.iter_mut();
    let traces = trace.files(files.len());
    let rows = files.iter_mut().zip(edits).zip(traces);
    // Files without callbacks keep their source revision. The declarations
    // of the others can have other addresses in what was resolved.
    let rows = (rows.enumerate())
        .map(|(slot, ((file, mut edits), trace))| {
            let id = FileId((start + slot) as u32);
            let resolved = &resolved.world.file(id).parsed.tree;
            for (at, ..) in &mut edits {
                *at = file.parsed.tree.address(resolved.node(*at).dense());
            }
            Rewriting {
                slot: id.0,
                file,
                edits,
                trace,
                wrappers: wrappers.next(),
            }
        })
        .filter(|row| !row.edits.is_empty())
        .map(|row| Mutex::new(Some(row)))
        .collect::<Vec<_>>();
    let changed = proverb_resolve::in_parallel(rows.len(), scope.threads, |i| {
        let row = rows[i].lock().unwrap().take();
        row.is_some_and(Rewriting::finish)
    });
    changed.contains(&true)
}

/// A file and what one round changes in it.
struct Rewriting<'a> {
    slot: u32,
    file: &'a mut Arc<FileInput>,
    edits: Vec<Edit>,
    trace: super::expansion::FileTrace<'a>,
    wrappers: Option<&'a mut crate::testing::FileWrappers>,
}

impl Rewriting<'_> {
    /// Rewrite the file, and report whether that was possible.
    fn finish(self) -> bool {
        let Self {
            slot,
            file,
            edits: mut changes,
            mut trace,
            wrappers,
        } = self;
        // Expand inner callbacks before wrapping a call that contains them.
        changes.sort_by_key(|e| e.0);
        let mut next = u32::MAX;
        changes.reverse();
        changes.retain(|e| {
            if file.parsed.tree.node(e.0).end_index() > next {
                return false;
            }
            next = e.0;
            true
        });
        trace.begin(&file.parsed.tree, file.text.len());
        let FileInput { parsed, text, .. } = Arc::make_mut(file);
        let changed = expand_expressions(parsed, text, slot, changes, |indices, translate| {
            trace.moved(translate);
            for test in wrappers.into_iter().flat_map(Arc::make_mut) {
                test.remap(indices, translate);
            }
        });
        if changed {
            trace.settle(parsed, text);
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_names_avoid_the_words_of_the_package() {
        let words = [
            "ProverbFn1_a",
            "ProverbFn2_aCall",
            "ProverbFn2_a_",
            "ProverbFn3",
        ];
        let mut taken: HashMap<_, Vec<_>> = HashMap::new();
        for word in words {
            taken.entry(beginning(word)).or_default().push(word);
        }
        for (name, expected) in [
            ("ProverbFn0_a", "ProverbFn0_a"),
            ("ProverbFn1_a", "ProverbFn1_a_"),
            ("ProverbFn2_a", "ProverbFn2_a__"),
            ("ProverbFn3_a", "ProverbFn3_a"),
        ] {
            assert_eq!(unused(&taken, name.into()), expected);
        }
    }
}
