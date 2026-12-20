//! Expand callback literals using provisional
//! type information. Only the second, ordinary check can admit generated code.
use proverb_resolve::{Def, PackageSource, Resolved, captures};
use proverb_syntax::{
    Kind as K, Node, Parsed,
    expansion::{Tokens, expand_expressions},
    quote,
};
use proverb_types::{Body, BodyCall, Checked, Kind, Mode, View};

mod scoped;

type Edit = (u32, Tokens, Tokens);

fn scalar(kind: Kind) -> Option<Tokens> {
    Some(match kind {
        Kind::Int(i) => Tokens::ident(i.name()),
        Kind::Bool => Tokens::literal("bool"),
        Kind::Char => Tokens::literal("char"),
        Kind::Float(32) => Tokens::literal("f32"),
        Kind::Float(64) => Tokens::literal("f64"),
        _ => return None,
    })
}

fn callback(
    resolved: &Resolved,
    checked: &Checked,
    file_id: proverb_resolve::FileId,
    enclosing: &Body,
    call: &BodyCall,
    position: usize,
    closure: Node<'_>,
) -> Option<Edit> {
    let sigs = &checked.sigs;
    let view = View {
        global: &sigs.interner,
        local: &enclosing.local,
    };
    let callee = &sigs.fns[call.function.0 as usize];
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
    let (_, inputs) = call
        .callback_inputs
        .iter()
        .find(|(i, _)| *i == closure.index())?;
    let mut methods = sigs
        .fns
        .iter()
        .filter(|f| f.trait_owner == Some(bound.interface) && f.owner.is_none());
    let method = methods.next()?;
    if methods.next().is_some()
        || method.logic
        || method.erase
        || method.written_receiver.is_some()
        || method.needs.iter().any(|n| !n.proof || n.conditional)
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
            Kind::Array(elem, Some(len)) => {
                let elem = input_type(view, elem, path)?;
                let len = Tokens::index(len.try_into().ok()?);
                return Some(quote!("[" [elem] ";" [len] "]"));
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
    let types = inputs
        .iter()
        .map(|&t| input_type(&view, t, &path))
        .collect::<Option<Vec<_>>>()?;
    let mut generics = Tokens::default();
    if !types.is_empty() {
        generics.splice(&Tokens::literal("<"));
        for t in &types {
            generics.splice(&quote!([t] ","));
        }
        generics.splice(&Tokens::literal(">"));
    }
    let interface = path(bound.interface)?;
    let mut children = closure.children().peekable();
    children.next_if(|n| n.kind() == K::CaptureList);
    let params = children.next()?;
    let annotation = if children.next_if(|n| n.kind() == K::Arrow).is_some() {
        Some(children.next()?)
    } else {
        None
    };
    let expr = children.next()?;
    let mut associated = Tokens::default();
    // Substitute every trait parameter, including independent state and
    // input types. The associated output can occur inside a return type.
    let signature_type = |t| match view.kind(t) {
        Kind::Param(i) if i > 0 => types.get(i as usize - 1).map(|t| quote!([t])),
        _ => input_type(&view, t, &path),
    };
    let inferred = enclosing.exprs.get(&expr.index()).copied();
    let mut result_type = |t, actual: Option<proverb_types::Ty>| {
        if let Kind::Associated(owner, member, _) = view.kind(t)
            && owner == bound.interface
        {
            let f = world.file(world.item(owner).file);
            let name = Tokens::capture(f.parsed.tree.node(member), &f.text);
            let output = match annotation {
                Some(a) if t == method.ret => Tokens::capture(a, &file.text),
                _ => actual
                    .and_then(|u| input_type(&view, u, &path))
                    .or_else(|| types.first().map(|t| quote!([t])))?,
            };
            associated = quote!("type" [name] "=" [output] ";");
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
    let result = annotation.map_or(result, |a| Tokens::capture(a, &file.text));
    if children.next().is_some() || params.kind() != K::Params || expr.is_token() {
        return None;
    }
    let mut parameters = params.children().filter(|n| n.kind() == K::ClosureParam);
    let mut arguments = Tokens::default();
    let mut names = Vec::new();
    let mut params_by_decl = Vec::new();
    for input in &method.params {
        let ty = signature_type(input.ty)?;
        let p = parameters.next()?;
        let name = p
            .child(K::IdentPat)
            .and_then(|n| n.child(K::Ident))
            .or_else(|| p.child(K::WildPat)?.child(K::Underscore))?;
        let ty = if p.child(K::Colon).is_some() {
            Tokens::capture(p.children().last()?, &file.text)
        } else if p.span() == name.span() {
            ty
        } else {
            return None;
        };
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
        params_by_decl.push((input.decl, arg));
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
    let mut copy = true;
    for entry in entries {
        if entry.mode != captures::Mode::Owned
            && !(entry.mode == captures::Mode::MutableOwned && method.receiver?.0 != Mode::Shr)
        {
            return None;
        }
        let local = enclosing.locals.get(&entry.declaration)?;
        if local.mode != Mode::Val {
            return None;
        }
        let field = Tokens::capture(tree.node(entry.token), &file.text);
        let t = input_type(&view, local.ty, &path)?;
        // Generic parameters are not representable in this module-level
        // record. Only derive Copy for concrete, known Copy environments.
        let field_copy = proverb_types::is_copy(view, sigs, &[], local.ty) == Some(true);
        copy &= field_copy;
        fields.splice(&quote!([field] ":" [t] ","));
        init.splice(&quote!([field] ":" [field] ","));
        if entry.mode == captures::Mode::MutableOwned {
            state.extend(
                outer
                    .iter()
                    .filter(|(_, decl)| *decl == entry.declaration)
                    .map(|(at, _)| *at),
            );
        } else if method.receiver?.0 == Mode::Val || field_copy {
            bindings.splice(&quote!("let" [field] "= self." [field] ";"));
        } else {
            bindings.splice(&quote!("let" [field] "= &self." [field] ";"));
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
    let contract = if method.needs.is_empty() {
        Tokens::default()
    } else {
        let def = world.file(method.file);
        let clause = def.parsed.tree.node(method.node).child(K::Needs)?;
        let refs = &resolved.files[method.file.0 as usize].uses;
        Tokens::capture_with(clause, &def.text, |at| {
            let Def::Local(l) = refs.iter().find(|r| r.at == at)?.def else {
                return None;
            };
            let (_, arg) = params_by_decl.iter().find(|(d, _)| *d == l.decl)?;
            Some(quote!([arg]))
        })
    };
    let derive = if copy {
        quote!("#[derive(Copy)]")
    } else {
        Tokens::default()
    };
    let decl = quote!([derive] "struct" [record] "{" [fields] "} impl" [interface] [generics] "for" [record]
        "{" [associated] "fn" [apply] "(" [receiver] [arguments] ") ->" [result] [contract] "{" [bindings] [body] "} }");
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
    for (slot, p) in parsed.iter().enumerate() {
        if p.tree.all().any(|n| n.kind() == K::ClosureType) {
            edits[slot] = scoped::lower(
                resolved,
                checked,
                proverb_resolve::FileId((start + slot) as u32),
            );
        }
    }
    // A changed signature needs a fresh check before its arguments
    // have contextual types, including calls from other source files.
    let signatures_changed = edits.iter().any(|e| !e.is_empty());
    for (i, body) in checked.bodies.iter().enumerate() {
        let Some(body) = body else { continue };
        let f = &checked.sigs.fns[i];
        let Some(slot) = (f.file.0 as usize).checked_sub(start) else {
            continue;
        };
        if signatures_changed || f.logic || f.erase {
            continue;
        }
        let file = resolved.world.file(f.file);
        for (&at, call) in &body.calls {
            let node = file.parsed.tree.node(at);
            let Some(args) = node.child(K::Args) else {
                continue;
            };
            for (pos, c) in args.children().filter(|n| !n.is_token()).enumerate() {
                if c.kind() == K::ClosureExpr
                    && let Some(edit) = callback(resolved, checked, f.file, body, call, pos, c)
                {
                    edits[slot].push(edit);
                }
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
