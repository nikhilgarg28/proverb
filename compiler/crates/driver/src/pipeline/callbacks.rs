//! Contextual lowering of capture-free unary callbacks. Infer the callee's
//! type arguments first. Only the second, normal pass may produce Core.
//! No callback name, trait name or method name is a compiler intrinsic.
use proverb_resolve::{Def, PackageSource, Resolved};
use proverb_syntax::{
    Kind as K, Node, Parsed,
    expansion::{Tokens, expand_callbacks},
    quote,
};
use proverb_types::{BodyCall, Checked, Kind, Mode, View};

type Edit = (u32, Tokens, Tokens);

fn callback(
    resolved: &Resolved,
    checked: &Checked,
    file_id: proverb_resolve::FileId,
    view: View<'_>,
    call: &BodyCall,
    closure: Node<'_>,
) -> Option<Edit> {
    let sigs = &checked.sigs;
    let callee = &sigs.fns[call.function.0 as usize];
    let [param] = callee.params.as_slice() else {
        return None;
    };
    if callee.logic || callee.erase || param.mode != Mode::Val {
        return None;
    }
    let Kind::Param(_) = view.kind(param.ty) else {
        return None;
    };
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
    let Kind::Int(int) = view.kind(concrete) else {
        return None;
    };
    let mut methods = sigs
        .fns
        .iter()
        .filter(|f| f.trait_owner == Some(bound.interface) && f.owner.is_none());
    let method = methods.next()?;
    let [input] = method.params.as_slice() else {
        return None;
    };
    if methods.next().is_some()
        || method.logic
        || method.erase
        || !matches!(method.receiver, Some((Mode::Shr, _)))
        || method.written_receiver.is_some()
        || !method.needs.is_empty()
        || input.mode != Mode::Val
        || method.ret_mode != Mode::Val
        || !matches!(view.kind(input.ty), Kind::Param(1))
        || input.ty != method.ret
    {
        return None;
    }
    let world = &resolved.world;
    let file = world.file(file_id);
    let node = world.item(bound.interface);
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
    let mut children = closure.children();
    let params = children.next()?;
    let expr = children.next()?;
    if children.next().is_some() || params.kind() != K::Params || expr.is_token() {
        return None;
    }
    let mut parameters = params.children().filter(|n| n.kind() == K::ClosureParam);
    let p = parameters.next()?;
    let name = p.child(K::IdentPat)?.child(K::Ident)?;
    if parameters.next().is_some() || p.span() != name.span() {
        return None;
    }
    // Never let lifting silently rebind an outer local to a module item.
    let inside = closure.index()..closure.end_index();
    if resolved.files[file_id.0 as usize].uses.iter().any(|u| {
        inside.contains(&u.at) && matches!(u.def, Def::Local(l) if !inside.contains(&l.decl))
    }) || inside
        .clone()
        .any(|i| matches!(file.parsed.tree.node(i).kind(), K::SelfLower | K::SelfUpper))
    {
        return None;
    }
    let mut fresh = format!("ProverbCallback{}", closure.span().start);
    while file.text.contains(&fresh) {
        fresh.push('_');
    }
    let record = Tokens::ident(fresh);
    let ty = Tokens::ident(int.name());
    let apply = Tokens::ident(&method.name);
    let arg = Tokens::capture(name, &file.text);
    let body = Tokens::capture(expr, &file.text);
    let decl = quote!("struct" [record] "{} impl" [path] "<" [ty] "> for" [record]
        "{ fn" [apply] "(&self," [arg] ":" [ty] ") ->" [ty] "{" [body] "} }");
    Some((closure.index(), quote!([record] "{}"), decl))
}

pub(super) fn lower(
    resolved: &Resolved,
    checked: &Checked,
    sources: &mut [PackageSource],
    parsed: &mut [Parsed],
    wrappers: &mut [Vec<crate::testing::ReportWrapper>],
) {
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
        for (&at, call) in &body.calls {
            let node = file.parsed.tree.node(at);
            let Some(c) = node.child(K::Args).and_then(|a| a.child(K::ClosureExpr)) else {
                continue;
            };
            let view = View {
                global: &checked.sigs.interner,
                local: &body.local,
            };
            if let Some(edit) = callback(resolved, checked, f.file, view, call, c) {
                edits[slot].push(edit);
            }
        }
    }
    let files = sources.iter_mut().flat_map(|s| s.files.iter_mut());
    for (slot, ((p, (_, text)), changes)) in parsed.iter_mut().zip(files).zip(edits).enumerate() {
        expand_callbacks(p, text, changes, |indices, translate| {
            if let Some(tests) = wrappers.get_mut(slot) {
                for test in tests {
                    test.remap(indices, translate);
                }
            }
        });
    }
}
