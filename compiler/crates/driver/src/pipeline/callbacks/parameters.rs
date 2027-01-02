//! Closure-typed parameters: whether a function only calls its closure or
//! passes it on, and the interface that its parameter then declares.
use super::{Edit, K, Node, Round, Tokens, item_path, quote};
use proverb_resolve::names::{BUILTIN, PLANNED, Standing};
use proverb_resolve::{Def, FileId, Resolved};
use proverb_syntax::{Tree, expansion::closure_parameter};
use proverb_types::{
    Body, BodyCall, FnSig, Selected, closure_inputs, closure_interface, implied_places,
    takes_closure,
};
use std::collections::{HashMap, HashSet};

/// Whether a function has a parameter whose type is written as a closure's.
pub(super) fn declares(r: &Resolved, f: &FnSig) -> bool {
    let tree = &r.world.file(f.file).parsed.tree;
    let params = tree.node(f.node).child(K::Params);
    params.is_some_and(|ps| ps.children().any(|p| p.child(K::ClosureType).is_some()))
}

/// Give the first of these parameters its interface. A following one then
/// sees the same generic signature as in an explicitly generic function.
pub(super) fn lower(round: Round<'_>, f: &FnSig) -> Option<Edit> {
    let source = round.resolved.world.file(f.file);
    let tree = &source.parsed.tree;
    let uses = &round.resolved.files[f.file.0 as usize].uses;
    // A specification and its implementation share one interface.
    let header = f.restates;
    let header = header.map_or(f, |id| &round.checked.sigs.fns[id.0 as usize]);
    let interface = round.names.fresh("ProverbFn", header, header.node);
    let interface = closure_parameter(
        tree,
        tree.node(f.node),
        &source.input(f.file),
        Some(&interface),
        |path, binding| {
            (uses.within(path.index()..path.end_index()).iter())
                .any(|u| matches!(u.def, Def::Local(l) if l.decl == binding.index()))
        },
    );
    interface.map(|(at, function, interface)| match f.restates {
        Some(_) => (at, function, Tokens::default()),
        None => (at, function, interface),
    })
}

/// Whether a declaration names a key of a `using` block, which a closure
/// uses without listing it (`fn.capture.all`).
pub(super) fn is_key(tree: &Tree, declaration: u32) -> bool {
    let around = std::iter::successors(tree.node(declaration).parent(), |n| n.parent());
    (around.take_while(|n| n.kind() != K::Block)).any(|n| n.kind() == K::UsingKey)
}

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
pub(super) fn fits(checked: &Selected, call: &BodyCall, pos: usize, literal: Node<'_>) -> bool {
    let sigs = &checked.sigs;
    let callee = &sigs.fns[call.function.0 as usize];
    let formal = callee.params[pos].ty;
    let bound = callee.bounds.iter().find(|b| b.receiver == formal);
    let interface = bound.and_then(|b| closure_interface(sigs, b.interface));
    interface.is_some_and(|interface| {
        let method = &sigs.fns[interface.method.0 as usize];
        closure_inputs(sigs, callee, pos, method).len() == arity(literal)
    })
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
    let uses = &r.files[from.0 as usize].uses;
    for u in uses.within(root.index()..root.end_index()) {
        let spelled = match u.def {
            Def::Item(id) => item_path(r, site, id),
            // a type or a trait of std that has no declaration there
            Def::Builtin(_) | Def::Planned(_) => match ruled(u.def) {
                Some(path) => Some(path),
                None => continue,
            },
            _ => continue,
        };
        let name = file.parsed.tree.node(u.at);
        if file.text.as_str()[..name.span().start as usize]
            .trim_end()
            .ends_with("::")
        {
            continue;
        }
        names.insert(u.at, spelled?);
    }
    Some(names)
}

/// The path of a type or trait of `std` that is there by rule, unless every
/// module has its name.
fn ruled(def: Def) -> Option<Tokens> {
    let (name, module, standing) = match def {
        Def::Builtin(i) => BUILTIN[i as usize],
        Def::Planned(i) => PLANNED[i as usize],
        _ => return None,
    };
    let named = module != "prim" && !matches!(standing, Standing::Function);
    named.then(|| quote!("std::" [Tokens::ident(module)] "::" [Tokens::ident(name)]))
}

pub(super) fn declared(r: &Resolved, f: &FnSig, pos: usize) -> bool {
    r.world
        .file(f.file)
        .parsed
        .tree
        .node(f.node)
        .child(K::Params)
        .and_then(|ps| ps.children().filter(|n| n.kind() == K::Param).nth(pos))
        .is_some_and(|p| p.child(K::ClosureType).is_some())
}

// Check the declaration even if nobody passes it a borrowed closure.
// A forwarding edge needs only the destination signature.
pub(super) fn valid_body(
    r: &Resolved,
    checked: &Selected,
    f: &FnSig,
    body: &Body,
    pos: usize,
) -> bool {
    let file = r.world.file(f.file);
    let (tree, text) = (&file.parsed.tree, &file.text);
    let Some(block) = tree.node(f.node).child(K::Block) else {
        return true;
    };
    invocations(
        r,
        f,
        block,
        f.params[pos].decl,
        if declared(r, f, pos) { "" } else { "invoke" },
    )
    .is_some_and(|forwarded| {
        forwarded.iter().all(|(at, idx)| {
            body.calls.get(at).is_some_and(|call| {
                let target = &checked.sigs.fns[call.function.0 as usize];
                let args = tree.node(*at).child(K::Args);
                let args = args.into_iter().flat_map(Node::children);
                let args = args.filter(|a| !a.is_token()).collect::<Vec<_>>();
                let implied = implied_places(&checked.sigs, target, &args, text);
                let mut positions = (0..target.params.len()).filter(|i| !implied.contains(i));
                let Some(idx) = &positions.nth(*idx) else {
                    return false;
                };
                declared(r, target, *idx) || takes_closure(&checked.sigs, target, *idx)
            })
        })
    })
}

fn invocations(
    r: &Resolved,
    f: &FnSig,
    block: Node<'_>,
    decl: u32,
    method: &str,
) -> Option<Vec<(u32, usize)>> {
    let file = r.world.file(f.file);
    let tree = &file.parsed.tree;
    let text = &file.text;
    let mut forwarded = Vec::new();
    // Process uses in source order so aliases are known before their
    // first use. Only a direct move into a simple binding preserves the
    // interface. Keep the let itself for the ordinary move checker.
    let mut bindings = HashSet::from([decl]);
    let refs = &r.files[f.file.0 as usize].uses;
    for u in refs.within(block.index()..block.end_index()) {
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
            // A closure that borrows this one calls it for the loan's time.
            if n.kind() == K::Capture && n.end_index() > u.at && n.child(K::Amp).is_some() {
                found = true;
                break;
            }
            if n.end_index() <= u.at || !matches!(n.kind(), K::MethodCall | K::CallExpr) {
                continue;
            }
            let args = n.child(K::Args)?;
            let called = n.children().next()?.span() == use_node.span()
                && if n.kind() == K::CallExpr {
                    method.is_empty()
                } else {
                    n.child(K::Ident)?.text(text) == method
                };
            if !called {
                let pos = args
                    .children()
                    .filter(|a| !a.is_token())
                    .position(|a| a.span() == use_node.span())?;
                forwarded.push((i, pos));
            }
            found = true;
            break;
        }
        if !found {
            return None;
        }
    }
    Some(forwarded)
}
