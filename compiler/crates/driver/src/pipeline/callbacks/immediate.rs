//! Specialize a closure-typed call after checking its signature. Pass the
//! places through private generic functions and a single-method trait.
//! Ordinary checking then sees each loan at every step of the call chain.
use super::{Edit, K, Node, Tokens, item_path};
use proverb_resolve::{Def, FileId, Resolved};
use proverb_syntax::{expansion::Input, quote};
use proverb_types::{Body, BodyCall, Checked, FnId, Kind, Mode};
use std::collections::{HashMap, HashSet};

pub(super) fn has_loans(c: Node<'_>) -> bool {
    c.child(K::CaptureList)
        .is_some_and(|l| l.children().any(|e| e.child(K::Amp).is_some()))
}

/// How many arguments a closure or a closure type takes.
pub(super) fn arity(n: Node<'_>) -> usize {
    let params = n.child(K::Params).unwrap_or(n);
    let param = |p: &Node<'_>| matches!(p.kind(), K::ClosureParam | K::Param);
    params.children().filter(param).count()
}

/// Whether a closure takes the arguments that the function it is passed to
/// calls it with. The type checker reports one that does not, and it stays
/// as it is written.
pub(super) fn fits(checked: &Checked, call: &BodyCall, pos: usize, literal: Node<'_>) -> bool {
    let sigs = &checked.sigs;
    let callee = &sigs.fns[call.function.0 as usize];
    let formal = callee.params[pos].ty;
    let bound = callee.bounds.iter().find(|b| b.receiver == formal);
    let methods = bound.and_then(|b| Some(&sigs.traits.get(&b.interface)?.methods));
    methods.is_some_and(|methods| match methods.as_slice() {
        [method] => sigs.fns[method.0 as usize].params.len() == arity(literal),
        _ => false,
    })
}

fn parameters(n: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    n.children().filter(|p| p.kind() == K::GenericParam)
}

fn callback_bound(generic: Node<'_>) -> Option<Node<'_>> {
    let mut bounds = generic
        .child(K::Bounds)?
        .children()
        .filter(|b| b.kind() == K::Bound);
    let path = bounds.next()?.child(K::PathType)?;
    bounds.next().is_none().then_some(path)
}

// A specialized declaration is checked in the caller's module. Retain
// item identities from the original body, including imported helpers.
// Never let a same-named function in the client replace a callee's item.
pub(super) fn paths(
    r: &Resolved,
    site: FileId,
    from: FileId,
    root: Node<'_>,
) -> Option<HashMap<u32, Tokens>> {
    let mut names = HashMap::new();
    if site == from {
        return Some(names);
    }
    let file = r.world.file(from);
    for u in &r.files[from.0 as usize].uses {
        if !(root.index()..root.end_index()).contains(&u.at) {
            continue;
        }
        let Def::Item(id) = u.def else { continue };
        let name = file.parsed.tree.node(u.at);
        if file.text.as_str()[..name.span().start as usize]
            .trim_end()
            .ends_with("::")
        {
            continue;
        }
        names.insert(u.at, item_path(r, site, id)?);
    }
    Some(names)
}

// Track the resolved binding, not its spelling. An argument is only a
// candidate until its callee has passed the same check.
#[derive(Default)]
struct Uses {
    opens: HashSet<u32>,
    forwarded: Vec<(u32, usize)>,
}

pub(super) fn declared(r: &Resolved, f: &proverb_types::FnSig, pos: usize) -> bool {
    r.world
        .file(f.file)
        .parsed
        .tree
        .node(f.node)
        .child(K::Params)
        .and_then(|ps| ps.children().filter(|n| n.kind() == K::Param).nth(pos))
        .is_some_and(|p| p.child(K::ClosureType).is_some())
}

pub(super) fn immediate(checked: &Checked, f: &proverb_types::FnSig, pos: usize) -> bool {
    takes_callback(&checked.sigs, f, pos)
}

/// Whether a parameter has the anonymous type that an expanded closure
/// parameter declares.
pub(super) fn takes_callback(
    sigs: &proverb_types::Sigs,
    f: &proverb_types::FnSig,
    pos: usize,
) -> bool {
    let Some(p) = f.params.get(pos) else {
        return false;
    };
    let Kind::Param(i) = sigs.interner.global_kind(p.ty) else {
        return false;
    };
    f.generics
        .get(i as usize)
        .is_some_and(|g| g.name.starts_with("$Closure"))
}

// Check the declaration even if nobody passes it a borrowed closure.
// A forwarding edge needs only the destination signature.
pub(super) fn valid_body(
    r: &Resolved,
    checked: &Checked,
    f: &proverb_types::FnSig,
    body: &Body,
    pos: usize,
) -> bool {
    let Some(block) = r
        .world
        .file(f.file)
        .parsed
        .tree
        .node(f.node)
        .child(K::Block)
    else {
        return true;
    };
    invocations(
        r,
        f,
        block,
        f.params[pos].decl,
        if declared(r, f, pos) { "" } else { "invoke" },
    )
    .is_some_and(|uses| {
        uses.forwarded.iter().all(|(at, idx)| {
            body.calls.get(at).is_some_and(|call| {
                let target = &checked.sigs.fns[call.function.0 as usize];
                declared(r, target, *idx) || immediate(checked, target, *idx)
            })
        })
    })
}

fn invocations(
    r: &Resolved,
    f: &proverb_types::FnSig,
    block: Node<'_>,
    decl: u32,
    method: &str,
) -> Option<Uses> {
    let file = r.world.file(f.file);
    let tree = &file.parsed.tree;
    let text = &file.text;
    let mut uses = Uses::default();
    // Process uses in source order so aliases are known before their
    // first use. Only a direct move into a simple binding preserves the
    // interface. Keep the let itself for the ordinary move checker.
    let mut bindings = HashSet::from([decl]);
    let mut refs = r.files[f.file.0 as usize]
        .uses
        .iter()
        .filter(|u| (block.index()..block.end_index()).contains(&u.at))
        .collect::<Vec<_>>();
    refs.sort_by_key(|u| u.at);
    for u in refs {
        if !matches!(u.def,Def::Local(l) if bindings.contains(&l.decl)) {
            continue;
        }
        let use_node = tree.node(u.at);

        let mut found = false;
        for i in (block.index()..u.at).rev() {
            let n = tree.node(i);
            if n.kind() == K::LetStmt
                && n.child(K::PathExpr)
                    .is_some_and(|a| a.span() == use_node.span())
            {
                bindings.insert(n.child(K::IdentPat)?.child(K::Ident)?.index());
                found = true;
                break;
            }
            if n.end_index() <= u.at || !matches!(n.kind(), K::MethodCall | K::CallExpr) {
                continue;
            }
            let args = n.child(K::Args)?;
            if method.is_empty()
                && n.kind() == K::CallExpr
                && n.children().next()?.span() == use_node.span()
            {
                found = true;
                break;
            }
            if n.kind() == K::MethodCall
                && n.children().next()?.span() == use_node.span()
                && n.child(K::Ident)?.text(text) == method
            {
                uses.opens.insert(args.children().next()?.index());
            } else {
                let pos = args
                    .children()
                    .filter(|a| !a.is_token())
                    .position(|a| a.span() == use_node.span())?;
                uses.forwarded.push((i, pos));
            }
            found = true;
            break;
        }
        if !found {
            return None;
        }
    }
    Some(uses)
}

pub(super) fn written_args(node: Node<'_>) -> Option<Node<'_>> {
    if node.kind() == K::MethodCall {
        return node.child(K::GenericArgs);
    }
    let base = node.children().next()?;
    base.child(K::GenericArgs)
        .or_else(|| base.children().last()?.child(K::GenericArgs))
}

fn overrides(checked: &Checked, id: FnId) -> Vec<FnId> {
    let sigs = &checked.sigs;
    let f = &sigs.fns[id.0 as usize];
    let mut overrides = Vec::new();
    if let Some(id) = f.trait_owner {
        for imp in sigs
            .impls
            .iter()
            .filter(|imp| matches!(imp.interface,Some((Def::Item(t),_)) if t==id))
        {
            for m in &imp.methods {
                let other = &sigs.fns[m.0 as usize];
                if other.name == f.name && other.restated_by.is_none() {
                    overrides.push(*m);
                }
            }
        }
    }
    overrides
}

// A method lookup can fix trait arguments that a free function cannot
// recover from its first parameter alone. Pass that evidence explicitly
// as a fieldless record alongside the receiver.
fn receiver_types(
    r: &Resolved,
    checked: &Checked,
    body: &Body,
    caller: &proverb_types::FnSig,
    call: &BodyCall,
    helper: &Tokens,
    site: FileId,
) -> Option<Tokens> {
    let target = &checked.sigs.fns[call.function.0 as usize];
    if target.trait_owner.is_none() || target.inherited_generics <= 1 {
        return Some(Tokens::default());
    }
    let view = proverb_types::View {
        global: &checked.sigs.interner,
        local: &body.local,
    };
    let mut ty = Tokens::default();
    for &arg in call.arguments.get(1..target.inherited_generics)? {
        let t = super::input_type(&view, arg, &caller.generics, &|id| item_path(r, site, id))?;
        ty.splice(&quote!([t] ","));
    }
    Some(quote!("{let witness:" [helper] "<" [ty] "> =" [helper] "{}; witness},"))
}

// One private interface per literal. Every helper in the call graph
// shares its place parameters. Intern helpers before visiting their
// bodies so branches and recursive calls cannot multiply expansion.
struct Chain<'a> {
    prefix: &'a str,
    types: &'a Tokens,
    places: &'a Tokens,
    forwards: &'a Tokens,
    reborrow: &'a Tokens,
    interface: &'a Tokens,
    target: proverb_resolve::ItemId,
    /// The literal, and the name that its call gives the function called.
    literal: Node<'a>,
    callee: Node<'a>,
    src: &'a Input<'a>,
    queue: Vec<(FnId, usize)>,
    names: HashMap<(FnId, usize), usize>,
    site: FileId,
    siblings: Vec<(FnId, FileId, Edit)>,
}

/// The edits that pass one literal's places down its call chain.
pub(crate) struct Expansion {
    /// The function that writes the literal.
    pub(super) owner: FnId,
    /// The functions of the chain, whose bodies the helpers copy.
    pub(super) copied: Vec<FnId>,
    /// The members of a dispatch family that each get a second method.
    pub(super) extended: Vec<FnId>,
    pub(super) edits: Vec<(FileId, Edit)>,
}

impl Chain<'_> {
    fn made(&self, part: &str) -> Tokens {
        Tokens::invented(format!("{}{part}", self.prefix), self.literal, self.src)
    }

    fn enqueue(&mut self, r: &Resolved, checked: &Checked, id: FnId, pos: usize) -> Tokens {
        let i = *self.names.entry((id, pos)).or_insert_with(|| {
            self.queue.push((id, pos));
            self.queue.len() - 1
        });
        let name = format!("{}Call{i}", self.prefix);
        let f = &checked.sigs.fns[id.0 as usize];
        let file = r.world.file(f.file);
        match file.parsed.tree.node(f.node).child(K::Ident) {
            Some(written) if i > 0 => Tokens::invented(name, written, &file.input(f.file)),
            _ => Tokens::invented(name, self.callee, self.src),
        }
    }

    fn redirects(
        &mut self,
        r: &Resolved,
        checked: &Checked,
        id: FnId,
        from: FileId,
        uses: &Uses,
        subst: impl Fn(u32) -> Option<Tokens> + Copy,
    ) -> Option<HashMap<u32, Tokens>> {
        let sigs = &checked.sigs;
        let f = &sigs.fns[id.0 as usize];
        let file = r.world.file(f.file);
        let tree = &file.parsed.tree;
        let text = &file.input(f.file);
        let reborrow = self.reborrow;
        let mut redirects = HashMap::new();
        if !uses.forwarded.is_empty() {
            // Prefix checking normally omits library bodies. Recover only
            // the forwarding body whose call identities we need.
            let recovered;
            let typed = if let Some(b) = checked.bodies.get(id.0 as usize)?.as_ref() {
                b
            } else {
                recovered = proverb_types::provisional_body(r, checked, id)?;
                &recovered
            };
            for &(at, arg_pos) in &uses.forwarded {
                let node = tree.node(at);
                let args = node.child(K::Args)?;
                let actual = args.children().filter(|a| !a.is_token()).nth(arg_pos)?;
                let call = typed.calls.get(&at)?;
                let sig = &sigs.fns[call.function.0 as usize];
                let next = sig.restated_by.unwrap_or(call.function);
                let target = &sigs.fns[next.0 as usize];
                let mut helper = self.enqueue(r, checked, next, arg_pos);
                let marker = self.made(&format!("Types{}", self.names[&(next, arg_pos)]));
                let mut first = Tokens::default();
                let base = node.children().next()?;
                let dispatch = !overrides(checked, next).is_empty();
                if !dispatch && from != self.site {
                    let path = super::module_prefix(r, from, self.site)?;
                    helper = quote!([path][helper]);
                }
                if let Some((mode, _)) = target.receiver {
                    if node.kind() != K::MethodCall {
                        return None;
                    }
                    let borrow = match mode {
                        Mode::Val => Tokens::default(),
                        Mode::Mut => quote!("&mut"),
                        Mode::Shr => quote!("&"),
                    };
                    let value = Tokens::capture_with(base, text, subst);
                    if dispatch {
                        helper = quote!([value] "." [helper]);
                    } else {
                        let evidence = receiver_types(r, checked, typed, f, call, &marker, from)?;
                        first = quote!([borrow][value] "," [evidence]);
                    }
                } else if node.kind() != K::CallExpr || base.kind() != K::PathExpr {
                    return None;
                }
                // Preserve written type arguments in the caller's scope.
                // The generated loan parameters precede the original ones.
                if let Some(written) = written_args(node) {
                    let types = self.types;
                    let mut generics = quote!("<"[types]);
                    if !dispatch && target.inherited_generics > 0 {
                        let view = proverb_types::View {
                            global: &sigs.interner,
                            local: &typed.local,
                        };
                        for &ty in call.arguments.get(..target.inherited_generics)? {
                            let arg = super::input_type(&view, ty, &f.generics, &|id| {
                                item_path(r, f.file, id)
                            })?;
                            generics.splice(&quote!([arg] ","));
                        }
                    }
                    for arg in written.children().filter(|n| !n.is_token()) {
                        let arg = Tokens::capture_with(arg, text, subst);
                        generics.splice(&quote!([arg] ","));
                    }
                    helper = quote!([helper][generics] ">");
                }
                // Avoid replacing an enclosing expression over a second use.
                if (at..node.end_index())
                    .any(|i| uses.opens.contains(&i) || redirects.contains_key(&i))
                    || redirects
                        .keys()
                        .any(|&i| (i..tree.node(i).end_index()).contains(&at))
                {
                    return None;
                }
                let open = args.children().next()?;
                let actuals = Tokens::capture_with(args, text, |i| {
                    if i == open.index() {
                        return Some(quote!("("[first]));
                    }
                    if i == actual.index() {
                        let value = Tokens::capture(actual, text);
                        return Some(quote!([value][reborrow]));
                    }
                    subst(i)
                });
                redirects.insert(at, quote!([helper][actuals]));
            }
        }
        Some(redirects)
    }

    fn helper(
        &mut self,
        r: &Resolved,
        checked: &Checked,
        site: FileId,
        index: usize,
        body: &Body,
    ) -> Option<Tokens> {
        let (id, pos) = self.queue[index];
        let name = self.enqueue(r, checked, id, pos);
        let Self {
            types,
            places,
            forwards,
            interface,
            ..
        } = *self;
        let this = self.made("Receiver");
        let owner = self.made("Self");
        let sigs = &checked.sigs;
        let f = &sigs.fns[id.0 as usize];
        let file = r.world.file(f.file);
        let tree = &file.parsed.tree;
        let text = &file.input(f.file);
        let item = tree.node(f.node);
        let block = item.child(K::Block)?;
        let params = item.child(K::Params)?;
        let param = params
            .children()
            .filter(|n| n.kind() == K::Param)
            .nth(pos)?;
        let formal = f.params.get(pos)?;
        let mut bounds = f.bounds.iter().filter(|b| b.receiver == formal.ty);
        let bound = bounds.next()?;
        if bounds.next().is_some() || formal.mode != Mode::Val || f.logic || f.erase {
            return None;
        }
        let Kind::Param(type_index) = sigs.interner.global_kind(formal.ty) else {
            return None;
        };
        let generic = f.generics.get(type_index as usize)?;
        let gs = item.child(K::Generics)?;
        let g = parameters(gs)
            .find(|p| p.child(K::Ident).is_some_and(|n| n.index() == generic.decl))?;
        let path = callback_bound(g)?;

        if bound.interface != self.target {
            return None;
        }
        let [method] = sigs.traits.get(&bound.interface)?.methods.as_slice() else {
            return None;
        };
        let method = &sigs.fns[method.0 as usize];
        let uses = invocations(r, f, block, formal.decl, &method.name)?;
        let mut overrides = overrides(checked, id);
        // A free helper using the default body would bypass an override.
        // Give the checked trait and each override a matching method so
        // ordinary method dispatch still chooses the implementation.
        if !overrides.is_empty() {
            overrides.push(id);
            for entry_id in overrides {
                let entry = &sigs.fns[entry_id.0 as usize];
                let source = r.world.file(entry.file);
                let tree = &source.parsed.tree;
                let text = &source.input(entry.file);
                let qualifier = super::module_prefix(r, entry.file, site)?;
                let interface = quote!([qualifier][interface]);
                let decl = tree.node(entry.node);
                let gs = decl.child(K::Generics)?;
                let formal = entry.params.get(pos)?;
                let Kind::Param(idx) = sigs.interner.global_kind(formal.ty) else {
                    return None;
                };
                let g = parameters(gs).find(|n| {
                    n.child(K::Ident)
                        .is_some_and(|id| id.index() == entry.generics[idx as usize].decl)
                })?;
                let path = callback_bound(g)?;
                let mut arguments = quote!([types]);
                if let Some(a) = path.children().last()?.child(K::GenericArgs) {
                    for arg in a.children().filter(|n| !n.is_token()) {
                        let arg = Tokens::capture(arg, text);
                        arguments.splice(&quote!([arg] ","));
                    }
                }
                let param = decl
                    .child(K::Params)?
                    .children()
                    .filter(|n| n.kind() == K::Param)
                    .nth(pos)?;
                let method_name = decl.child(K::Ident)?;
                let open = gs.children().next()?;
                let invokes =
                    invocations(r, entry, decl.child(K::Block)?, formal.decl, &method.name)?;
                let redirects =
                    self.redirects(r, checked, entry_id, entry.file, &invokes, |_| None)?;
                let extra = Tokens::capture_with(decl, text, |i| {
                    if i == method_name.index() {
                        return Some(quote!([name]));
                    }
                    if i == open.index() {
                        return Some(quote!("<"[types]));
                    }
                    if i == path.index() {
                        return Some(quote!([interface] "<" [arguments] ">"));
                    }
                    if i == param.index() {
                        let p = Tokens::capture(param, text);
                        return Some(quote!([p][places]));
                    }
                    if invokes.opens.contains(&i) {
                        return Some(quote!("("[forwards]));
                    }
                    redirects.get(&i).map(|v| quote!([v]))
                });
                let original = Tokens::capture(decl, text);
                self.siblings.push((
                    entry_id,
                    entry.file,
                    (decl.index(), quote!([original][extra]), Tokens::default()),
                ));
            }
            return Some(Tokens::default());
        }
        let mut function_params = quote!([types]);
        let mut self_param = Tokens::default();
        let mut evidence = Tokens::default();
        let mut decl = Tokens::default();
        let mut self_ty = quote!([owner]);
        if let Some((mode, _)) = f.receiver {
            if let Some(id) = f.owner {
                let imp = &sigs.impls[id.0 as usize];
                if imp.interface.is_some() {
                    return None;
                }
                let file = r.world.file(imp.file);
                let decl = file.parsed.tree.node(imp.node);
                if let Some(ps) = decl.child(K::Generics) {
                    let imports = paths(r, site, imp.file, ps)?;
                    for p in parameters(ps) {
                        let p = Tokens::capture_with(p, &file.input(imp.file), |i| {
                            imports.get(&i).map(|p| quote!([p]))
                        });
                        function_params.splice(&quote!([p] ","));
                    }
                }
                self_ty = super::input_type(
                    &proverb_types::View {
                        global: &sigs.interner,
                        local: &body.local,
                    },
                    imp.self_ty,
                    &imp.generics,
                    &|id| item_path(r, site, id),
                )?;
            } else {
                let id = f.trait_owner?;
                let tr = r.world.item(id);
                let source = r.world.file(tr.file);
                let text = &source.input(tr.file);
                let mut path = item_path(r, site, id)?;
                let mut inherited = Tokens::default();
                if let Some(params) = source.parsed.tree.node(tr.node).child(K::Generics) {
                    let names = paths(r, site, tr.file, params)?;
                    let mut arguments = Tokens::default();
                    for p in parameters(params) {
                        let arg = Tokens::capture(p.child(K::Ident)?, text);
                        arguments.splice(&quote!([arg] ","));
                        let param = Tokens::capture_with(p, text, |i| {
                            names.get(&i).map(|path| quote!([path]))
                        });
                        inherited.splice(&quote!([param] ","));
                    }
                    path.splice(&quote!("<"[arguments] ">"));
                    let marker = self.made(&format!("Types{index}"));
                    let witness = format!("_{}Evidence", self.prefix);
                    let witness = Tokens::invented(witness, self.literal, self.src);
                    decl = quote!("struct" [marker] "<" [arguments] "> {}");
                    evidence = quote!("," [witness] ":" [marker] "<" [arguments] ">");
                }
                // Keep Self before the trait parameters, as in the
                // resolved call's inherited type argument list.
                function_params.splice(&quote!([owner] ":" [path] "," [inherited]));
            }
            let borrow = match mode {
                Mode::Val => Tokens::default(),
                Mode::Mut => quote!("&mut"),
                Mode::Shr => quote!("&"),
            };
            self_param = quote!([this] ":" [borrow] [self_ty][evidence]);
        }
        let imports = paths(r, site, f.file, item)?;
        let subst = |i| match tree.node(i).kind() {
            K::SelfUpper => Some(quote!([self_ty])),
            K::SelfLower => Some(quote!([this])),
            _ => imports.get(&i).map(|path| quote!([path])),
        };

        let redirects = self.redirects(r, checked, id, site, &uses, subst)?;
        let mut target_args = quote!([types]);
        if let Some(a) = path.children().last()?.child(K::GenericArgs) {
            for arg in a.children().filter(|n| !n.is_token()) {
                let arg = Tokens::capture_with(arg, text, subst);
                target_args.splice(&quote!([arg] ","));
            }
        }
        for p in parameters(gs) {
            let p = Tokens::capture_with(p, text, |i| {
                if i == path.index() {
                    Some(quote!([interface] "<" [target_args] ">"))
                } else {
                    subst(i)
                }
            });
            function_params.splice(&quote!([p] ","));
        }
        let new_fn = Tokens::capture_with(item, text, |i| {
            if item.child(K::Ident).is_some_and(|n| n.index() == i) {
                return Some(quote!([name]));
            }
            if item.child(K::Vis).is_some_and(|n| n.index() == i) {
                return Some(Tokens::default());
            }
            if i == gs.index() {
                return Some(quote!("<" [function_params] ">"));
            }
            if params.child(K::SelfParam).is_some_and(|n| n.index() == i) {
                return Some(quote!([self_param]));
            }
            if i == param.index() {
                let p = Tokens::capture(param, text);
                return Some(quote!([p][places]));
            }
            if uses.opens.contains(&i) {
                return Some(quote!("("[forwards]));
            }
            redirects.get(&i).map(|v| quote!([v])).or_else(|| subst(i))
        });

        decl.splice(&new_fn);
        Some(decl)
    }
}

pub(super) fn expand(
    round: super::Round<'_>,
    id: FnId,
    body: &Body,
    at: u32,
    call: &BodyCall,
    pos: usize,
) -> Option<Expansion> {
    let super::Round {
        resolved: r,
        checked,
        names,
    } = round;
    let sigs = &checked.sigs;
    let owner = &sigs.fns[id.0 as usize];
    let site = owner.file;
    let caller = r.world.file(site);
    let src = &caller.input(site);
    let node = caller.parsed.tree.node(at);
    let args = node.child(K::Args)?;
    let literal = args.children().filter(|n| !n.is_token()).nth(pos)?;
    if literal.kind() != K::ClosureExpr || !has_loans(literal) {
        return None;
    }
    // The helper introduces fresh type parameters. Never silently
    // discard an explicit instantiation and re-infer different types.
    if node.child(K::GenericArgs).is_some()
        || (node.kind() == K::CallExpr && {
            let callee = node.children().next()?;
            (callee.index()..callee.end_index())
                .any(|i| caller.parsed.tree.node(i).kind() == K::GenericArgs)
        })
    {
        return None;
    }
    let signature = &sigs.fns[call.function.0 as usize];
    if !immediate(checked, signature, pos) {
        return None;
    }
    let f = signature
        .restated_by
        .map_or(signature, |id| &sigs.fns[id.0 as usize]);
    let formal = f.params.get(pos)?;
    let bound = f.bounds.iter().find(|b| b.receiver == formal.ty)?;
    let trait_item = r.world.item(bound.interface);
    let tf = r.world.file(trait_item.file);
    let trait_src = &tf.input(trait_item.file);
    let tr = tf.parsed.tree.node(trait_item.node);
    let [method] = sigs.traits.get(&bound.interface)?.methods.as_slice() else {
        return None;
    };
    let method = &sigs.fns[method.0 as usize];
    if method.logic || method.erase || method.receiver?.0 == Mode::Val {
        return None;
    }
    let receiver = tf
        .parsed
        .tree
        .node(method.node)
        .child(K::Params)?
        .child(K::SelfParam)?;
    let prefix = names.fresh("ProverbBorrow", owner, at);
    let made = |part: String, node| Tokens::invented(format!("{prefix}{part}"), node, src);
    let interface = made("Target".into(), literal);
    let this = made("Receiver".into(), node.children().next()?);
    let mut types = Tokens::default();
    let mut places = Tokens::default();
    let mut forwards = Tokens::default();
    let mut reborrow = Tokens::default();
    let mut arguments = Tokens::default();
    let mut loans = Tokens::default();
    let mut owned = Tokens::default();
    let mut receiver_loan = false;
    let mut holds = Tokens::default();
    let list = literal.child(K::CaptureList)?;
    for entry in list.children().filter(|n| n.kind() == K::Capture) {
        let capture = Tokens::capture(entry, src);
        if entry.child(K::Amp).is_none() {
            owned.splice(&quote!([capture] ","));
            continue;
        }
        let ident = entry
            .child(K::Ident)
            .or_else(|| entry.child(K::SelfLower))?;
        receiver_loan |= ident.kind() == K::SelfLower;
        let arg = super::capture_name(ident, src, &prefix);
        let t = made(format!("T{}", entry.index() - at), ident);
        let p = made(format!("Place{}", entry.index() - at), ident);
        let mode = if entry.child(K::Mut).is_some() {
            quote!("&mut")
        } else {
            quote!("&")
        };
        types.splice(&quote!([t] ","));
        places.splice(&quote!("," [p] ":" [mode] [t]));
        reborrow.splice(&quote!(","[mode][p]));
        forwards.splice(&quote!([mode] [p] ","));
        loans.splice(&quote!([arg] ","));
        let alias = made(format!("Alias{}", entry.index() - at), entry);
        holds.splice(&quote!("let" [alias] "=" [capture] ";"));
        arguments.splice(&quote!(","[mode][alias]));
    }
    let trait_paths = paths(r, site, trait_item.file, tr)?;
    let qualify_trait = |i| trait_paths.get(&i).map(|path| quote!([path]));
    let mut trait_params = quote!([types]);
    if let Some(ps) = tr.child(K::Generics) {
        for p in parameters(ps) {
            let p = Tokens::capture_with(p, trait_src, qualify_trait);
            trait_params.splice(&quote!([p] ","));
        }
    }
    let target = tr.child(K::Ident)?;
    let new_trait = Tokens::capture_with(tr, trait_src, |i| {
        if i == target.index() {
            return Some(quote!([interface] "<" [trait_params] ">"));
        }
        if tr.child(K::Generics).is_some_and(|n| n.index() == i)
            || tr.child(K::Vis).is_some_and(|n| n.index() == i)
        {
            return Some(Tokens::default());
        }
        if i == receiver.index() {
            let recv = Tokens::capture(receiver, trait_src);
            return Some(quote!([recv][places]));
        }
        qualify_trait(i)
    });

    let callee = match node.kind() {
        K::MethodCall => node.child(K::Ident)?,
        _ => node.children().next()?,
    };
    let mut chain = Chain {
        literal,
        callee,
        src,
        prefix: &prefix,
        types: &types,
        places: &places,
        forwards: &forwards,
        reborrow: &reborrow,
        interface: &interface,
        target: bound.interface,
        queue: Vec::new(),
        names: HashMap::new(),
        site,
        siblings: Vec::new(),
    };
    let target = signature.restated_by.unwrap_or(call.function);
    let name = chain.enqueue(r, checked, target, pos);
    let mut new_fn = Tokens::default();
    let mut index = 0;
    while index < chain.queue.len() {
        new_fn.splice(&chain.helper(r, checked, site, index, body)?);
        index += 1;
    }
    let dispatch = !overrides(checked, target).is_empty();
    let copied = chain.queue.iter().map(|(id, _)| *id).collect();
    let mut extended = Vec::new();
    let mut edits = Vec::new();
    for (member, file, edit) in chain.siblings {
        extended.push(member);
        edits.push((file, edit));
    }
    let new_trait = if edits.iter().any(|(file, _)| *file != site) {
        quote!("pub"[new_trait])
    } else {
        new_trait
    };
    let mut setup = Tokens::default();
    let mut first = Tokens::default();
    if let Some((mode, _)) = f.receiver {
        if node.kind() != K::MethodCall {
            return None;
        }
        let borrow = match mode {
            Mode::Val => Tokens::default(),
            Mode::Mut => quote!("&mut"),
            Mode::Shr => quote!("&"),
        };
        let base = node.children().next()?;
        let value = Tokens::capture(base, src);
        let mut inner = base;
        while matches!(inner.kind(), K::ParenExpr | K::WithPerms | K::ByExpr) {
            inner = inner.children().find(|n| !n.is_token())?;
        }
        let place = matches!(inner.kind(), K::PathExpr | K::FieldExpr | K::IndexExpr)
            || (inner.kind() == K::PrefixExpr && inner.child(K::Star).is_some())
            || body
                .calls
                .get(&inner.index())
                .is_some_and(|call| sigs.fns[call.function.0 as usize].ret_mode != Mode::Val);
        if place || mode == Mode::Val {
            setup.splice(&quote!("let" [this] "=" [borrow] [value] ";"));
        } else {
            setup.splice(&quote!("let mut" [this] "=" [value] ";"));
        }
        if !dispatch {
            let marker = made("Types0".into(), literal);
            let evidence = receiver_types(r, checked, body, owner, call, &marker, site)?;
            first.splice(&quote!([borrow][this] "," [evidence]));
        }
    } else if node.kind() != K::CallExpr {
        return None;
    }
    let bar = literal.child(K::Params)?.children().next()?;
    let callback = Tokens::capture_with(literal, src, |i| {
        if i == list.index() {
            return Some(quote!("[" [owned] "]"));
        }
        if i == bar.index() {
            return Some(quote!("|"[loans]));
        }
        let n = caller.parsed.tree.node(i);
        if receiver_loan && n.kind() == K::SelfLower {
            return Some(super::capture_name(n, src, &prefix));
        }
        None
    });
    // Hold the captured places from the literal through evaluation of
    // later arguments. Preserve effects of the receiver and earlier args.
    let mut earlier = Vec::new();
    for arg in args.children().filter(|a| !a.is_token()).take(pos) {
        let temp = made(format!("Before{}", arg.index() - at), arg);
        let value = Tokens::capture(arg, src);
        setup.splice(&quote!("let" [temp] "=" [value] ";"));
        let mode = if arg.kind() != K::RefExpr {
            Tokens::default()
        } else if arg.child(K::Mut).is_some() {
            quote!("&mut")
        } else {
            quote!("&")
        };
        earlier.push((arg.index(), quote!([mode][temp])));
    }
    setup.splice(&holds);
    let open = args.children().next()?;
    let actuals = Tokens::capture_with(args, src, |i| {
        if let Some((_, value)) = earlier.iter().find(|(at, _)| *at == i) {
            return Some(quote!([value]));
        }
        if i == open.index() {
            return Some(quote!("("[first]));
        }
        if i == literal.index() {
            return Some(quote!([callback][arguments]));
        }
        None
    });
    let invoke = if dispatch {
        quote!([this] "." [name])
    } else {
        name
    };
    edits.push((
        site,
        (
            at,
            quote!("{" [setup][invoke][actuals] "}"),
            quote!([new_trait][new_fn]).made_for(literal, src),
        ),
    ));
    Some(Expansion {
        owner: id,
        copied,
        extended,
        edits,
    })
}
