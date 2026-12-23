//! Give a directly called local closure a private single-method target.
//! Construction remains at the let, including every alias establishing
//! a loan. Ordinary resolution and checking run again on the entire block.
use super::{Edit, K, Tokens, input_type, item_path};
use proverb_resolve::{Def, Resolved};
use proverb_syntax::quote;
use proverb_types::{Body, Checked, View};
use std::collections::HashSet;

pub(super) struct Sites<'a> {
    block: super::Node<'a>,
    calls: Vec<super::Node<'a>>,
    forwards: HashSet<u32>,
    pub(super) escapes: bool,
}

// Only a direct call or a forwarded closure-typed argument can pass
// the held places alongside the callback. All other uses need a value.
pub(super) fn sites<'a>(
    resolved: &'a Resolved,
    checked: &Checked,
    f: &proverb_types::FnSig,
    body: &Body,
    stmt: super::Node<'a>,
) -> Option<Sites<'a>> {
    let file = f.file;
    let tree = &resolved.world.file(file).parsed.tree;
    let name = stmt.child(K::IdentPat)?.child(K::Ident)?;
    let block = (f.node..stmt.index())
        .rev()
        .map(|j| tree.node(j))
        .find(|b| b.kind() == K::Block && b.end_index() > stmt.index())?;
    let refs = &resolved.files[file.0 as usize].uses;
    let mut bindings = HashSet::from([name.index()]);
    let mut moves = HashSet::new();
    for i in stmt.end_index()..block.end_index() {
        let n = tree.node(i);
        if n.kind() == K::LetStmt
            && n.child(K::Colon).is_none()
            && let Some(path) = n.child(K::PathExpr)
            && let Some(alias) = n.child(K::IdentPat).and_then(|p| p.child(K::Ident))
            && let Some(u) = refs.iter().find(|u| {
                (path.index()..path.end_index()).contains(&u.at)
                    && matches!(u.def,Def::Local(l) if bindings.contains(&l.decl))
            })
        {
            bindings.insert(alias.index());
            moves.insert(u.at);
        }
    }
    let uses = refs
        .iter()
        .filter(|u| {
            matches!(u.def,Def::Local(l) if bindings.contains(&l.decl)) && !moves.contains(&u.at)
        })
        .map(|u| u.at)
        .collect::<HashSet<_>>();
    let calls = (stmt.end_index()..block.end_index())
        .map(|j| tree.node(j))
        .filter(|n| {
            n.kind() == K::CallExpr
                && n.children().next().is_some_and(|p| {
                    p.kind() == K::PathExpr && (p.index()..p.end_index()).any(|j| uses.contains(&j))
                })
        })
        .collect::<Vec<_>>();
    let mut forwards = HashSet::new();
    let literal = stmt.child(K::ClosureExpr)?;
    for (&at, call) in &body.calls {
        let callee = &checked.sigs.fns[call.function.0 as usize];
        let declaration = resolved
            .world
            .file(callee.file)
            .parsed
            .tree
            .node(callee.node);
        let (Some(actual), Some(formal)) =
            (tree.node(at).child(K::Args), declaration.child(K::Params))
        else {
            continue;
        };
        for (position, (arg, p)) in actual
            .children()
            .filter(|n| !n.is_token())
            .zip(formal.children().filter(|n| n.kind() == K::Param))
            .enumerate()
        {
            if arg.kind() == K::PathExpr
                && (p.child(K::ClosureType).is_some()
                    || (super::immediate::has_loans(literal)
                        && super::immediate::immediate(checked, callee, position)
                        && call
                            .callback_inputs
                            .iter()
                            .any(|(pos, at, _)| *pos == position && *at == literal.index())))
                && (arg.index()..arg.end_index()).any(|j| uses.contains(&j))
            {
                forwards.insert(arg.index());
            }
        }
    }
    let escapes = calls.len() + forwards.len() != uses.len();
    Some(Sites {
        block,
        calls,
        forwards,
        escapes,
    })
}

pub(super) fn lower(
    round: super::Round<'_>,
    f: &proverb_types::FnSig,
    body: &Body,
) -> Option<Edit> {
    let super::Round {
        resolved,
        checked,
        names,
    } = round;
    let owner = f.node;
    let file = f.file;
    let tree = &resolved.world.file(file).parsed.tree;
    let item = tree.node(owner);
    for i in owner..item.end_index() {
        let stmt = tree.node(i);
        if stmt.kind() != K::LetStmt {
            continue;
        }
        let Some(c) = stmt.child(K::ClosureExpr) else {
            continue;
        };
        let Some(name) = stmt.child(K::IdentPat).and_then(|p| p.child(K::Ident)) else {
            continue;
        };
        let annotation = stmt.child(K::ClosureType);
        if !body.locals.contains_key(&name.index())
            || (stmt.child(K::Colon).is_some() && annotation.is_none())
        {
            continue;
        }
        let Sites {
            block,
            calls,
            forwards,
            escapes,
        } = sites(resolved, checked, f, body, stmt)?;
        if calls.is_empty() && annotation.is_none() && forwards.is_empty() {
            continue;
        }
        let view = View {
            global: &checked.sigs.interner,
            local: &body.local,
        };
        let src = &resolved.world.file(file).input(file);
        let targets = calls
            .iter()
            .filter_map(|call| call.children().next().map(|p| p.index()))
            .collect::<HashSet<_>>();
        let opens = calls
            .iter()
            .filter_map(|call| call.child(K::Args)?.children().next().map(|p| p.index()))
            .collect::<HashSet<_>>();

        // A generic consumer supplies a stronger signature than a bare
        // call. Use its method for both forms, with one environment.
        let context = body
            .calls
            .iter()
            .filter_map(|(at, call)| {
                let (pos, _, inputs) = call
                    .callback_inputs
                    .iter()
                    .find(|(_, index, _)| *index == c.index())?;
                Some((at, call, *pos, inputs))
            })
            .min_by_key(|(at, _, _, _)| **at);
        if annotation.is_none()
            && !super::immediate::has_loans(c)
            && let Some((_, call, pos, _)) = context
        {
            let super::Callback {
                edit: (_, init, decl),
                qualified,
                mode,
            } = super::callback(round, f, body, call, pos, c)?;
            let expanded = Tokens::capture_with(block, src, |at| {
                if at == c.index() {
                    return Some(quote!([init]));
                }
                if targets.contains(&at) {
                    return Some(quote!([qualified]));
                }
                let call = calls.iter().find(|call| {
                    call.child(K::Args)
                        .and_then(|a| a.children().next())
                        .is_some_and(|open| open.index() == at)
                })?;
                let target = Tokens::capture(call.children().next()?, src);
                Some(quote!("(" [mode] [target] ","))
            });
            return Some((block.index(), expanded, decl));
        }
        let scope = super::Scope::of(f, resolved);
        let prefix = names.fresh("ProverbLocal", f, c.index());
        let made = |part: &str| Tokens::invented(format!("{prefix}{part}"), c, src);
        let make = made("Make");
        let interface = made("Target");
        let invoke = Tokens::invented(format!("{prefix}Invoke"), name, src);
        let mut setup = Tokens::default();
        let mut inputs = Tokens::default();
        let mut args = Tokens::default();
        let mut owned = Tokens::default();
        let mut receiver_loan = false;
        let mut loans = Tokens::default();
        let mut mutable = false;
        let mut seen = HashSet::new();
        let list = c.child(K::CaptureList);
        let params = c.child(K::Params)?;
        let open = params.children().next()?;
        let idents = params
            .children()
            .filter_map(|p| p.child(K::IdentPat)?.child(K::Ident))
            .map(|n| n.text(src))
            .collect::<HashSet<_>>();
        if let Some(list) = list {
            for entry in list.children().filter(|e| e.kind() == K::Capture) {
                let ident = entry
                    .child(K::Ident)
                    .or_else(|| entry.child(K::SelfLower))?;
                if !seen.insert(ident.text(src)) || idents.contains(ident.text(src)) {
                    return None;
                }
                let capture = Tokens::capture(entry, src);
                if entry.child(K::Amp).is_none() {
                    mutable |= entry.child(K::Mut).is_some();
                    owned.splice(&quote!([capture] ","));
                    continue;
                }
                // A loan is never put in a value. Only direct calls can
                // supply its extra argument at every invocation.
                if escapes {
                    return None;
                }
                let local = resolved.files[file.0 as usize]
                    .uses
                    .iter()
                    .find(|u| u.at == ident.index())?;
                let Def::Local(l) = local.def else {
                    return None;
                };
                let ty = input_type(&view, body.locals.get(&l.decl)?.ty, scope.params, &|id| {
                    item_path(resolved, file, id)
                })?;
                let alias = format!("{prefix}Alias{}", entry.index() - c.index());
                let alias = Tokens::invented(alias, entry, src);
                let mode = if entry.child(K::Mut).is_some() {
                    quote!("&mut")
                } else {
                    quote!("&")
                };
                receiver_loan |= ident.kind() == K::SelfLower;
                let param = super::capture_name(ident, src, &prefix);
                setup.splice(&quote!("let" [alias] "=" [capture] ";"));
                inputs.splice(&quote!("," [param] ":" [mode] [ty]));
                args.splice(&quote!([mode][alias] ","));
                loans.splice(&quote!([param] ","));
            }
        }
        if let Some(ty) = annotation
            && ty.children().filter(|n| n.kind() == K::Param).count()
                != params
                    .children()
                    .filter(|n| n.kind() == K::ClosureParam)
                    .count()
        {
            return None;
        }
        let expected = context.and_then(|(_, call, pos, args)| {
            let sig = &checked.sigs.fns[call.function.0 as usize];
            let bound = sig
                .bounds
                .iter()
                .find(|b| b.receiver == sig.params[pos].ty)?;
            let [method] = checked
                .sigs
                .traits
                .get(&bound.interface)?
                .methods
                .as_slice()
            else {
                return None;
            };
            Some((&checked.sigs.fns[method.0 as usize], args))
        });
        let mut forward_params = Tokens::default();
        let mut forward_args = Tokens::default();
        // In f(f(x)) the outer argument is still unknown. Each
        // parameter can use any resolved call as a source of context.
        // The final check enforces a single signature at every call.
        for (index, p) in params
            .children()
            .filter(|p| p.kind() == K::ClosureParam)
            .enumerate()
        {
            let mut inferred_mode = Tokens::default();
            let ty = if let Some(ty) = annotation {
                let param = ty.children().filter(|n| n.kind() == K::Param).nth(index)?;
                Tokens::capture(param.children().find(|n| !n.is_token())?, src)
            } else if let Some((method, args)) = expected {
                let input = method.params.get(index)?;
                let ty = match view.kind(input.ty) {
                    proverb_types::Kind::Param(i) if i > 0 => *args.get(i as usize - 1)?,
                    _ => input.ty,
                };
                let ty = input_type(&view, ty, scope.params, &|id| item_path(resolved, file, id))?;
                inferred_mode = match input.mode {
                    proverb_types::Mode::Val => Tokens::default(),
                    proverb_types::Mode::Shr => quote!("&"),
                    proverb_types::Mode::Mut => quote!("&mut"),
                };
                quote!([inferred_mode][ty])
            } else if p.child(K::Colon).is_some() {
                Tokens::capture(p.children().last()?, src)
            } else {
                calls.iter().find_map(|call| {
                    let arg = call
                        .child(K::Args)?
                        .children()
                        .filter(|a| !a.is_token())
                        .nth(index)?;
                    input_type(&view, *body.exprs.get(&arg.index())?, scope.params, &|id| {
                        item_path(resolved, file, id)
                    })
                })?
            };
            let id = format!("{prefix}Arg{}", p.index() - c.index());
            let id = Tokens::invented(id, p.children().next()?, src);
            inputs.splice(&quote!("," [id] ":" [ty]));
            forward_params.splice(&quote!([id] ","));
            let mode = annotation
                .and_then(|ty| ty.children().filter(|n| n.kind() == K::Param).nth(index))
                .and_then(|p| p.child(K::RefType))
                .map(|r| {
                    if r.child(K::Mut).is_some() {
                        quote!("&mut")
                    } else {
                        quote!("&")
                    }
                })
                .unwrap_or(inferred_mode);
            forward_args.splice(&quote!([mode][id] ","));
        }
        let receiver = if mutable {
            quote!("&mut self")
        } else {
            quote!("&self")
        };
        let (output, result) = if let Some(ty) = annotation {
            let result = if ty.child(K::Arrow).is_some() {
                Tokens::capture(ty.children().last()?, src)
            } else {
                quote!("()")
            };
            (Tokens::default(), result)
        } else {
            (quote!("type Output;"), quote!("Self::Output"))
        };
        let cb = made("F");
        // The binding creates the environment. The permission is borrowed
        // on each invocation, including calls through forwarded aliases.
        let power = made("Power");
        let mut decl = quote!("trait" [interface] [scope.declarations] "{" [output] "type" [power] ": ?Discard + std::perm::Fungible; fn" [invoke] "(" [receiver] [inputs] ") ->" [result] "needs(&Self::" [power] "); }");
        // Supply explicit type evidence without giving the caller a name
        // for the callback type. The witness has zero runtime fields.
        let mut witness = Tokens::default();
        let mut evidence = Tokens::default();
        if !scope.params.is_empty() {
            let marker = made("Context");
            decl.splice(&quote!("struct" [marker] [scope.declarations] "{}"));
            witness = quote!("_context:" [marker] [scope.arguments] ",");
            evidence =
                quote!("{let context:" [marker] [scope.arguments] "=" [marker] "{};context},");
        }
        decl.splice(&quote!("fn" [make] "<" [scope.formals] [cb] ":" [interface] [scope.arguments] ">(" [witness] "f:" [cb] ") ->" [cb] "{ f }"));
        let literal = Tokens::capture_with(c, src, |at| {
            if receiver_loan && tree.node(at).kind() == K::SelfLower {
                return Some(super::capture_name(tree.node(at), src, &prefix));
            }
            if list.is_some_and(|l| l.index() == at) {
                return Some(quote!("[" [owned] "]"));
            }
            if at == open.index() && !loans.is_empty() {
                return Some(quote!("|"[loans]));
            }
            None
        });
        let borrow = if mutable { quote!("&mut") } else { quote!("&") };
        let start = stmt.children().next()?.index();
        let replacement = Tokens::capture_with(block, src, |at| {
            if forwards.contains(&at) {
                let target = Tokens::capture(tree.node(at), src);
                let forward = quote!("[" [borrow] [target] "," [args] "] |" [forward_params] "|" [target] "." [invoke] "(" [args] [forward_args] ")");
                return Some(quote!([forward]));
            }
            if at == start {
                return Some(quote!([setup] "let"));
            }
            if at == c.index() {
                return Some(quote!([make] "(" [evidence] [literal] ")"));
            }
            if annotation.is_some_and(|t| t.index() == at)
                || stmt.child(K::Colon).is_some_and(|t| t.index() == at)
            {
                return Some(Tokens::default());
            }
            if targets.contains(&at) {
                let target = Tokens::capture(tree.node(at), src);
                return Some(quote!([target] "." [invoke]));
            }
            if !args.is_empty() && opens.contains(&at) {
                return Some(quote!("("[args]));
            }
            None
        });
        return Some((block.index(), replacement, decl.made_for(c, src)));
    }
    None
}
