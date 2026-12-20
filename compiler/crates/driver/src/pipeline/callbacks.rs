//! Lower a direct callback argument using the selected function's trait
//! bound. Only the second, ordinary check can admit the generated impl.
use proverb_resolve::{Def, PackageSource, Resolved, captures};
use proverb_syntax::{
    Kind as K, Node, Parsed,
    expansion::{Tokens, expand_expressions},
    quote,
};
use proverb_types::{Body, BodyCall, Checked, Kind, Mode, View};

type Edit = (u32, Tokens, Tokens);

fn scalar(kind: Kind) -> Option<Tokens> {
    Some(match kind {
        Kind::Int(i) => Tokens::ident(i.name()),
        Kind::Bool => Tokens::literal("bool"),
        Kind::Char => Tokens::literal("char"),
        _ => return None,
    })
}

fn callback(
    resolved: &Resolved,
    checked: &Checked,
    file_id: proverb_resolve::FileId,
    enclosing: &Body,
    call: &BodyCall,
    closure: Node<'_>,
) -> Option<Edit> {
    let sigs = &checked.sigs;
    let view = View {
        global: &sigs.interner,
        local: &enclosing.local,
    };
    let callee = &sigs.fns[call.function.0 as usize];
    // A seed or budget can precede the callback.
    let param = callee.params.last()?;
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
    let [ty] = bound.arguments.as_slice() else {
        return None;
    };
    let concrete = match view.kind(*ty) {
        Kind::Param(i) => *call.arguments.get(i as usize)?,
        _ => *ty,
    };
    let mut methods = sigs
        .fns
        .iter()
        .filter(|f| f.trait_owner == Some(bound.interface) && f.owner.is_none());
    let method = methods.next()?;
    if methods.next().is_some()
        || method.logic
        || method.erase
        || method.written_receiver.is_some()
        || !method.needs.is_empty()
        || method.ret_mode != Mode::Val
    {
        return None;
    }
    let receiver = match method.receiver?.0 {
        Mode::Shr => Tokens::literal("&self"),
        Mode::Mut => Tokens::literal("&mut self"),
        _ => return None,
    };
    let world = &resolved.world;
    let file = world.file(file_id);
    let path = |id| {
        let node = world.item(id);
        let mut path = Tokens::default();
        if world.in_std(node.module) {
            for segment in &world.module(node.module).path {
                path.splice(&Tokens::ident(segment));
                path.splice(&Tokens::literal("::"));
            }
        } else if node.module != file.module {
            return None;
        }
        path.splice(&Tokens::ident(&node.name));
        Some(path)
    };
    // Reconstruct denotable input types in the generated implementation.
    // An unresolved projection must wait for an earlier callback to expand.
    fn input_type(
        view: &View<'_>,
        ty: proverb_types::Ty,
        path: &impl Fn(proverb_resolve::ItemId) -> Option<Tokens>,
    ) -> Option<Tokens> {
        let kind = view.kind(ty);
        let (mut out, list, end) = match kind {
            Kind::Adt(id, l) => {
                let mut out = path(id)?;
                if view.list(l).is_empty() {
                    return Some(out);
                }
                out.splice(&Tokens::literal("<"));
                (out, l, ">")
            }
            Kind::Tuple(l) => (Tokens::literal("("), l, ")"),
            _ => return scalar(kind),
        };
        for &arg in view.list(list) {
            out.splice(&input_type(view, arg, path)?);
            out.splice(&Tokens::literal(","));
        }
        out.splice(&Tokens::literal(end));
        Some(out)
    }
    let ty = input_type(&view, concrete, &path)?;
    let interface = path(bound.interface)?;
    let mut children = closure.children().peekable();
    children.next_if(|n| n.kind() == K::CaptureList);
    let params = children.next()?;
    let annotation = if children.next_if(|n| n.kind() == K::Arrow).is_some() {
        Some(children.next()?)
    } else {
        None
    };
    let mut associated = Tokens::default();
    let result = match view.kind(method.ret) {
        Kind::Param(1) => quote!([ty]),
        Kind::Tuple(l) if view.list(l).is_empty() => Tokens::literal("()"),
        Kind::Adt(id, l) if matches!(view.list(l), [arg] if matches!(view.kind(*arg),Kind::Param(1))) =>
        {
            let name = path(id)?;
            quote!([name] "<" [ty] ">")
        }
        Kind::Adt(id, l) if matches!(view.list(l),[arg] if matches!(view.kind(*arg), Kind::Tuple(t) if view.list(t).is_empty())) =>
        {
            let name = path(id)?;
            quote!([name] "<()>")
        }
        Kind::Associated(owner, member, _) if owner == bound.interface => {
            let f = world.file(world.item(owner).file);
            let name = Tokens::capture(f.parsed.tree.node(member), &f.text);
            let output = match annotation {
                Some(t) => Tokens::capture(t, &file.text),
                None => quote!([ty]),
            };
            associated = quote!("type" [name] "=" [output] ";");
            output
        }
        kind => scalar(kind)?,
    };
    if annotation.is_some() && associated.is_empty() {
        return None;
    }
    let expr = children.next()?;
    if children.next().is_some() || params.kind() != K::Params || expr.is_token() {
        return None;
    }
    let mut parameters = params.children().filter(|n| n.kind() == K::ClosureParam);
    let mut arguments = Tokens::default();
    let mut names = Vec::new();
    for input in &method.params {
        if !matches!(view.kind(input.ty), Kind::Param(1)) {
            return None;
        }
        let p = parameters.next()?;
        let name = p
            .child(K::IdentPat)
            .and_then(|n| n.child(K::Ident))
            .or_else(|| p.child(K::WildPat)?.child(K::Underscore))?;
        if p.span() != name.span() {
            return None;
        }
        names.push(name.text(&file.text));
        let arg = if name.kind() == K::Underscore {
            let mut unused = format!("_ignored{}", name.index());
            while file.text.contains(&unused) {
                unused.push('_');
            }
            Tokens::ident(unused)
        } else {
            Tokens::capture(name, &file.text)
        };
        let mode = match input.mode {
            Mode::Val => Tokens::default(),
            Mode::Mut => Tokens::literal("&mut"),
            Mode::Shr => Tokens::literal("&"),
        };
        arguments.splice(&quote!("," [arg] ":" [mode] [ty]));
    }
    if parameters.next().is_some() {
        return None;
    }
    let inside = closure.index()..closure.end_index();
    let tree = &file.parsed.tree;
    if inside
        .clone()
        .any(|i| matches!(tree.node(i).kind(), K::SelfLower | K::SelfUpper | K::Move))
    {
        return None;
    }
    let uses = &resolved.files[file_id.0 as usize].uses;
    let outer = uses
        .iter()
        .filter_map(|u| match u.def {
            Def::Local(l) if inside.contains(&u.at) && !inside.contains(&l.decl) => {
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
        |name| names.contains(&name),
        outer.iter().copied(),
    )
    .ok()?;
    let mut fields = Tokens::default();
    let mut init = Tokens::default();
    let mut bindings = Tokens::default();
    let mut state = std::collections::HashSet::new();
    for entry in entries {
        // Stored environments currently carry owned scalar values only.
        if entry.mode != captures::Mode::Owned
            && !(entry.mode == captures::Mode::MutableOwned && method.receiver?.0 == Mode::Mut)
        {
            return None;
        }
        let local = enclosing.locals.get(&entry.declaration)?;
        if local.mode != Mode::Val {
            return None;
        }
        let field = Tokens::capture(tree.node(entry.token), &file.text);
        let t = scalar(view.kind(local.ty))?;
        fields.splice(&quote!([field] ":" [t] ","));
        init.splice(&quote!([field] ":" [field] ","));
        if entry.mode == captures::Mode::MutableOwned {
            state.extend(
                outer
                    .iter()
                    .filter(|(_, decl)| *decl == entry.declaration)
                    .map(|(at, _)| *at),
            );
        } else {
            bindings.splice(&quote!("let" [field] "= self." [field] ";"));
        }
    }
    let mut fresh = format!("ProverbCallback{}", closure.span().start);
    while file.text.contains(&fresh) {
        fresh.push('_');
    }
    let record = Tokens::ident(fresh);
    let apply = Tokens::ident(&method.name);
    let body = Tokens::capture_with(expr, &file.text, |at| {
        if !state.contains(&at) {
            return None;
        }
        let field = Tokens::capture(tree.node(at), &file.text);
        Some(quote!("self."[field]))
    });
    let decl = quote!("struct" [record] "{" [fields] "} impl" [interface] "<" [ty] "> for" [record]
        "{" [associated] "fn" [apply] "(" [receiver] [arguments] ") ->" [result] "{" [bindings] [body] "} }");
    Some((closure.index(), quote!([record] "{" [init] "}"), decl))
}

pub(super) fn lower(
    resolved: &Resolved,
    checked: &Checked,
    sources: &mut [PackageSource],
    parsed: &mut [Parsed],
    wrappers: &mut [Vec<crate::testing::ReportWrapper>],
) -> bool {
    let mut changed = false;
    let start = resolved.world.files.len() - parsed.len();
    let mut edits: Vec<Vec<Edit>> = (0..parsed.len()).map(|_| Vec::new()).collect();
    for (i, body) in checked.bodies.iter().enumerate() {
        let Some(body) = body else { continue };
        let f = &checked.sigs.fns[i];
        let Some(slot) = (f.file.0 as usize).checked_sub(start) else {
            continue;
        };
        if f.logic || f.erase {
            continue;
        }
        let file = resolved.world.file(f.file);
        // Keep the scope precisely at the receiver evaluation point.
        // A block expression also preserves short circuiting and siblings.
        for (&at, loan) in &body.lends {
            let call = file.parsed.tree.node(at);
            if call.kind() != K::MethodCall || loan.mode != Mode::Shr {
                continue;
            }
            let mut fresh = format!("_proverb_loan_{}", call.span().start);
            while file.text.contains(&fresh) {
                fresh.push('_');
            }
            let local = Tokens::ident(fresh);
            let place = Tokens::capture(file.parsed.tree.node(loan.place), &file.text);
            let mut suffix = Tokens::default();
            for part in call.children().skip_while(|c| c.kind() != K::Dot) {
                suffix.splice(&Tokens::capture(part, &file.text));
            }
            edits[slot].push((
                at,
                quote!("{ using" [place] ".lend() as" [local] "{" [local] [suffix] "} }"),
                Tokens::default(),
            ));
        }
        for (&at, call) in &body.calls {
            let node = file.parsed.tree.node(at);
            let Some(c) = node.child(K::Args).and_then(|a| {
                a.children()
                    .filter(|n| !n.is_token())
                    .last()
                    .filter(|n| n.kind() == K::ClosureExpr)
            }) else {
                continue;
            };
            if let Some(edit) = callback(resolved, checked, f.file, body, call, c) {
                edits[slot].push(edit);
            }
        }
    }
    let files = sources.iter_mut().flat_map(|s| s.files.iter_mut());
    for (slot, ((p, (_, text)), changes)) in parsed.iter_mut().zip(files).zip(edits).enumerate() {
        // Expand inner callbacks before wrapping a call that contains them.
        let mut changes = changes;
        changes.sort_by_key(|e| e.0);
        let mut next = u32::MAX;
        changes.reverse();
        changes.retain(|e| {
            if p.tree.node(e.0).end_index() > next {
                return false;
            }
            next = e.0;
            true
        });
        changed |= expand_expressions(p, text, changes, |indices, translate| {
            if let Some(tests) = wrappers.get_mut(slot) {
                for test in tests {
                    test.remap(indices, translate);
                }
            }
        });
    }
    changed
}
