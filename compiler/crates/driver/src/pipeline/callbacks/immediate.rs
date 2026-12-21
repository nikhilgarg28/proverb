//! A callback passed by value may borrow only when all uses in the
//! selected body are direct invocations. Thread its places through a
//! private generic function and a single-method trait. The normal check
//! then sees every loan at both the consumer and the invocation.
use super::{Edit, K, Node, Tokens, item_path};
use proverb_resolve::{Def, FileId, Resolved};
use proverb_syntax::quote;
use proverb_types::{Body, BodyCall, Checked, Kind, Mode};
use std::collections::{HashMap, HashSet};

pub(super) fn has_loans(c: Node<'_>) -> bool {
    c.child(K::CaptureList)
        .is_some_and(|l| l.children().any(|e| e.child(K::Amp).is_some()))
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
fn paths(r: &Resolved, site: FileId, from: FileId, root: Node<'_>) -> Option<HashMap<u32, Tokens>> {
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
        if file.text[..name.span().start as usize]
            .trim_end()
            .ends_with("::")
        {
            continue;
        }
        names.insert(u.at, item_path(r, site, id)?);
    }
    Some(names)
}

fn invocations(
    r: &Resolved,
    f: &proverb_types::FnSig,
    block: Node<'_>,
    decl: u32,
    method: &str,
) -> Option<HashSet<u32>> {
    // Every read of the binding must be the receiver of the one
    // method. In particular, moving it into a record or returning it
    // is not an invocation, even on an unreachable branch.
    let file = r.world.file(f.file);
    let tree = &file.parsed.tree;
    let text = &file.text;
    let mut opens = HashSet::new();
    for u in &r.files[f.file.0 as usize].uses {
        if !matches!(u.def,Def::Local(l) if l.decl==decl) {
            continue;
        }
        let use_node = tree.node(u.at);
        let invoke = (block.index()..u.at)
            .rev()
            .map(|i| tree.node(i))
            .find(|n| {
                n.kind() == K::MethodCall
                    && n.children()
                        .next()
                        .is_some_and(|v| v.span() == use_node.span())
            })?;
        if invoke.child(K::Ident)?.text(text) != method {
            return None;
        }
        opens.insert(invoke.child(K::Args)?.children().next()?.index());
    }
    Some(opens)
}

pub(super) fn expand(
    r: &Resolved,
    checked: &Checked,
    site: FileId,
    body: &Body,
    at: u32,
    call: &BodyCall,
    pos: usize,
) -> Option<Vec<Edit>> {
    let sigs = &checked.sigs;
    let caller = r.world.file(site);
    let src = &caller.text;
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
    let f = signature
        .restated_by
        .map_or(signature, |id| &sigs.fns[id.0 as usize]);
    let file = r.world.file(f.file);
    let tree = &file.parsed.tree;
    let text = &file.text;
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
    let Kind::Param(index) = sigs.interner.global_kind(formal.ty) else {
        return None;
    };
    let generic = f.generics.get(index as usize)?;
    let gs = item.child(K::Generics)?;
    let g =
        parameters(gs).find(|p| p.child(K::Ident).is_some_and(|n| n.index() == generic.decl))?;
    let path = callback_bound(g)?;
    let trait_item = r.world.item(bound.interface);
    let tf = r.world.file(trait_item.file);
    let tr = tf.parsed.tree.node(trait_item.node);
    let [method] = sigs.traits.get(&bound.interface)?.methods.as_slice() else {
        return None;
    };
    let method = &sigs.fns[method.0 as usize];
    if method.logic || method.erase || method.receiver?.0 == Mode::Val || !method.needs.is_empty() {
        return None;
    }
    let receiver = tf
        .parsed
        .tree
        .node(method.node)
        .child(K::Params)?
        .child(K::SelfParam)?;
    let opens = invocations(r, f, block, formal.decl, &method.name)?;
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
                    if other.file != site || f.file != site {
                        return None;
                    }
                    overrides.push(other);
                }
            }
        }
    }
    let mut prefix = format!("ProverbBorrow{}At{}", site.0, at);
    while src.contains(&prefix) || text.contains(&prefix) || tf.text.contains(&prefix) {
        prefix.push('_');
    }
    let name = Tokens::ident(format!("{prefix}Call"));
    let interface = Tokens::ident(format!("{prefix}Target"));
    let this = Tokens::ident(format!("{prefix}Receiver"));
    let owner = Tokens::ident(format!("{prefix}Self"));
    let mut types = Tokens::default();
    let mut places = Tokens::default();
    let mut forwards = Tokens::default();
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
        let arg = super::capture_name(ident, src);
        let t = Tokens::ident(format!("{prefix}T{}", entry.index()));
        let p = Tokens::ident(format!("{prefix}Place{}", entry.index()));
        let mode = if entry.child(K::Mut).is_some() {
            quote!("&mut")
        } else {
            quote!("&")
        };
        types.splice(&quote!([t] ","));
        places.splice(&quote!("," [p] ":" [mode] [t]));
        forwards.splice(&quote!([mode] [p] ","));
        loans.splice(&quote!([arg] ","));
        let alias = Tokens::ident(format!("{prefix}Alias{}", entry.index()));
        holds.splice(&quote!("let" [alias] "=" [capture] ";"));
        arguments.splice(&quote!(","[mode][alias]));
    }
    let trait_paths = paths(r, site, trait_item.file, tr)?;
    let qualify_trait = |i| trait_paths.get(&i).map(|path| quote!([path]));
    let mut trait_params = quote!([types]);
    if let Some(ps) = tr.child(K::Generics) {
        for p in parameters(ps) {
            let p = Tokens::capture_with(p, &tf.text, qualify_trait);
            trait_params.splice(&quote!([p] ","));
        }
    }
    let target = tr.child(K::Ident)?;
    let new_trait = Tokens::capture_with(tr, &tf.text, |i| {
        if i == target.index() {
            return Some(quote!([interface] "<" [trait_params] ">"));
        }
        if tr.child(K::Generics).is_some_and(|n| n.index() == i)
            || tr.child(K::Vis).is_some_and(|n| n.index() == i)
        {
            return Some(Tokens::default());
        }
        if i == receiver.index() {
            let recv = Tokens::capture(receiver, &tf.text);
            return Some(quote!([recv][places]));
        }
        qualify_trait(i)
    });
    let mut siblings = Vec::new();
    // A free helper using the default body would bypass an override.
    // Give the checked trait and each override a matching method so
    // ordinary method dispatch still chooses the implementation.
    if !overrides.is_empty() {
        overrides.push(f);
        for entry in overrides {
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
            let invokes = invocations(r, entry, decl.child(K::Block)?, formal.decl, &method.name)?;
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
                if invokes.contains(&i) {
                    return Some(quote!("("[forwards]));
                }
                None
            });
            let original = Tokens::capture(decl, text);
            siblings.push((decl.index(), quote!([original][extra]), Tokens::default()));
        }
    }
    let mut function_params = quote!([types]);
    let mut setup = Tokens::default();
    let mut first = Tokens::default();
    let mut self_param = Tokens::default();
    let mut self_ty = quote!([owner]);
    if let Some((mode, _)) = f.receiver {
        if node.kind() != K::MethodCall {
            return None;
        }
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
                    let p = Tokens::capture_with(p, &file.text, |i| {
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
            if r.world
                .file(tr.file)
                .parsed
                .tree
                .node(tr.node)
                .child(K::Generics)
                .is_some()
            {
                return None;
            }
            let path = item_path(r, site, id)?;
            function_params.splice(&quote!([owner] ":" [path] ","));
        }
        let borrow = match mode {
            Mode::Val => Tokens::default(),
            Mode::Mut => quote!("&mut"),
            Mode::Shr => quote!("&"),
        };
        self_param = quote!([this] ":" [borrow] [self_ty]);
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
        if siblings.is_empty() {
            first.splice(&quote!([borrow][this] ","));
        }
    } else if node.kind() != K::CallExpr {
        return None;
    }
    let imports = paths(r, site, f.file, item)?;
    let subst = |i| match tree.node(i).kind() {
        K::SelfUpper => Some(quote!([self_ty])),
        K::SelfLower => Some(quote!([this])),
        _ => imports.get(&i).map(|path| quote!([path])),
    };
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
        if opens.contains(&i) {
            return Some(quote!("("[forwards]));
        }
        subst(i)
    });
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
            return Some(super::capture_name(n, src));
        }
        None
    });
    // Hold the captured places from the literal through evaluation of
    // later arguments. Preserve effects of the receiver and earlier args.
    let mut earlier = Vec::new();
    for arg in args.children().filter(|a| !a.is_token()).take(pos) {
        if arg.kind() == K::ClosureExpr {
            return None;
        }
        let temp = Tokens::ident(format!("{prefix}Before{}", arg.index()));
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
    if siblings.is_empty() {
        siblings.push((
            at,
            quote!("{" [setup] [name][actuals] "}"),
            quote!([new_trait][new_fn]),
        ));
    } else {
        siblings.push((
            at,
            quote!("{" [setup] [this] "." [name][actuals] "}"),
            new_trait,
        ));
    }
    Some(siblings)
}
