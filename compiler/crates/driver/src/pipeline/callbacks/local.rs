//! Give a directly called local closure a private single-method target.
//! Construction remains at the let, including every alias establishing
//! a loan. Ordinary resolution and checking run again on the entire block.
use super::{Edit, K, Node, Tokens, input_type, parameters::arity, signature};
use proverb_resolve::{Def, Resolved, captures};
use proverb_syntax::quote;
use proverb_types::{Body, Mode, Selected, View};
use std::collections::HashSet;

pub(super) struct Sites<'a> {
    block: Node<'a>,
    calls: Vec<Node<'a>>,
    forwards: HashSet<u32>,
    pub(super) escapes: bool,
}

// Only a direct call or a forwarded closure-typed argument can pass
// the held places alongside the callback. All other uses need a value.
pub(super) fn sites<'a>(
    resolved: &'a Resolved,
    checked: &Selected,
    f: &proverb_types::FnSig,
    body: &Body,
    stmt: Node<'a>,
) -> Option<Sites<'a>> {
    let file = f.file;
    let tree = &resolved.world.file(file).parsed.tree;
    let name = stmt.child(K::IdentPat)?.child(K::Ident)?;
    let block = (f.node..stmt.index())
        .rev()
        .map(|j| tree.node(j))
        .find(|b| b.kind() == K::Block && b.end_index() > stmt.index())?;
    // A local name is used only in the block that binds it.
    let refs = &resolved.files[file.0 as usize].uses;
    let mut bindings = HashSet::from([name.index()]);
    let mut moves = HashSet::new();
    for i in stmt.end_index()..block.end_index() {
        let n = tree.node(i);
        if n.kind() == K::LetStmt
            && n.child(K::Colon).is_none()
            && let Some(path) = n.child(K::PathExpr)
            && let Some(alias) = n.child(K::IdentPat).and_then(|p| p.child(K::Ident))
            && let Some(u) = (refs.within(path.index()..path.end_index()).iter())
                .find(|u| matches!(u.def,Def::Local(l) if bindings.contains(&l.decl)))
        {
            bindings.insert(alias.index());
            moves.insert(u.at);
        }
    }
    let uses = (refs.within(block.index()..block.end_index()).iter())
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
    let text = &resolved.world.file(file).text;
    for (&at, call) in &body.calls {
        let callee = signature(&checked.sigs, call.function);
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
        let args = (actual.children().filter(|n| !n.is_token())).collect::<Vec<_>>();
        let implied = proverb_types::implied_places(&checked.sigs, callee, &args, text);
        let formals = formal.children().filter(|n| n.kind() == K::Param);
        let formals = formals.enumerate().filter(|(i, _)| !implied.contains(i));
        for (arg, (position, p)) in args.into_iter().zip(formals) {
            if arg.kind() == K::PathExpr
                && (p.child(K::ClosureType).is_some()
                    || proverb_types::takes_closure(&checked.sigs, callee, position))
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
        ..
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
            && !super::parameters::has_loans(c)
            && let Some((_, call, pos, _)) = context
            && !proverb_types::takes_closure(
                &checked.sigs,
                &checked.sigs.fns[call.function.0 as usize],
                pos,
            )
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
        let site = super::Site { resolved, file };
        let scope = super::Binders::of(f, resolved, &checked.sigs);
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
        let uses = &resolved.files[file.0 as usize].uses;
        let named = |entry: Node<'_>| {
            let name = entry.captured_name()?;
            match uses.within(name.index()..name.end_index()).first()?.def {
                Def::Local(l) => Some((l.decl, body.locals.get(&l.decl)?)),
                _ => None,
            }
        };
        let entries = list.into_iter().flat_map(|l| l.children());
        let entries = entries.filter(|e| e.kind() == K::Capture);
        let entries = entries.filter_map(|entry| {
            let local = named(entry);
            let written = || entry.children().find(|n| n.kind().is_type_node());
            Some(captures::Capture {
                token: match local {
                    Some(_) => entry.captured_name()?.index(),
                    None => written()?.index(),
                },
                declaration: local.map(|(declaration, _)| declaration),
                mode: match (entry.child(K::Amp), entry.child(K::Mut)) {
                    (None, None) => captures::Mode::Owned,
                    (None, Some(_)) => captures::Mode::MutableOwned,
                    (Some(_), None) => captures::Mode::Shared,
                    (Some(_), Some(_)) => captures::Mode::Exclusive,
                },
            })
        });
        let entries = entries.collect::<Vec<_>>();
        let facts = super::facts::all(resolved, file, view, body, &entries).ok()?;
        // Facts about a borrowed place are arguments of each call, as the
        // place is, and so are the copies that they are about.
        let lent = super::facts::about_loans(&facts, &entries);
        let alias_of = |token: u32, at: Node<'_>| {
            Tokens::invented(format!("{prefix}Alias{}", token - c.index()), at, src)
        };
        if let Some(list) = list {
            for entry in list.children().filter(|e| e.kind() == K::Capture) {
                let local = named(entry).and_then(|(declaration, local)| {
                    Some((entry.captured_name()?, declaration, local))
                });
                if let Some((name, ..)) = local
                    && (!seen.insert(name.text(src)) || idents.contains(name.text(src)))
                {
                    return None;
                }
                let capture = Tokens::capture(entry, src);
                let within = entry.index()..entry.end_index();
                if lent && let Some(fact) = facts.iter().find(|f| within.contains(&f.token)) {
                    if escapes {
                        return None;
                    }
                    let alias = alias_of(fact.token, entry);
                    let about = |_: Node<'_>, local| {
                        let entry = entries.iter().find(|e| e.declaration == Some(local))?;
                        Some(alias_of(entry.token, tree.node(entry.token)))
                    };
                    let (held, value) = (fact.ty(src, about), fact.value(src));
                    setup.splice(&quote!("let" [alias] ":" [held] "=" [value] ";"));
                    let param = fact.name(c, src, &prefix);
                    let ty = fact.ty(src, |at, _| Some(super::capture_name(at, src, &prefix)));
                    inputs.splice(&quote!("," [param] ":" [ty]));
                    args.splice(&quote!([alias] ","));
                    loans.splice(&quote!([param] ":" [ty] ","));
                    continue;
                }
                if lent
                    && entry.child(K::Amp).is_none()
                    && let Some((name, declaration, local)) = local
                    && facts.iter().any(|fact| fact.mentions(declaration))
                {
                    let declared = proverb_types::Scope {
                        generics: scope.params,
                        ..proverb_types::Scope::of(f)
                    };
                    let copy = proverb_types::is_copy(view, &checked.sigs, declared, local.ty);
                    if entry.child(K::Mut).is_some() || !copy || escapes {
                        return None;
                    }
                    let alias = alias_of(name.index(), entry);
                    let param = super::capture_name(name, src, &prefix);
                    let ty = input_type(&view, local.ty, scope.params, site)?;
                    setup.splice(&quote!("let" [alias] "=" [capture] ";"));
                    inputs.splice(&quote!("," [param] ": &" [ty]));
                    args.splice(&quote!("&" [alias] ","));
                    loans.splice(&quote!([param] ","));
                    continue;
                }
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
                let token = local.map(|(name, ..)| name);
                let token = token.or_else(|| entry.children().find(|n| n.kind().is_type_node()))?;
                let alias = alias_of(token.index(), entry);
                let (mode, borrow) = if entry.child(K::Mut).is_some() {
                    (quote!("&mut"), captures::Mode::Exclusive)
                } else {
                    (quote!("&"), captures::Mode::Shared)
                };
                let (param, ty, capture) = if let Some((name, _, local)) = local {
                    receiver_loan |= name.kind() == K::SelfLower;
                    (super::capture_name(name, src, &prefix), local.ty, capture)
                } else {
                    let written = entry.children().find(|n| n.kind().is_type_node())?;
                    let param = format!("_{prefix}Held{}", entry.index() - c.index());
                    let param = Tokens::invented(param, entry, src);
                    let ty = *body.exprs.get(&written.index())?;
                    (param, ty, super::held(written, borrow, src))
                };
                let ty = input_type(&view, ty, scope.params, site)?;
                setup.splice(&quote!("let" [alias] "=" [capture] ";"));
                inputs.splice(&quote!("," [param] ":" [mode] [ty]));
                args.splice(&quote!([mode][alias] ","));
                loans.splice(&quote!([param] ","));
            }
        }
        if annotation.is_some_and(|ty| arity(ty) != arity(c)) {
            return None;
        }
        let expected = context.and_then(|(_, call, pos, args)| {
            let sig = signature(&checked.sigs, call.function);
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
            let method = signature(&checked.sigs, *method);
            let inputs = proverb_types::closure_inputs(&checked.sigs, sig, pos, method);
            Some((inputs, args))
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
            } else if let Some((inputs, args)) = expected {
                let input = inputs.get(index)?;
                let ty = match view.kind(input.ty) {
                    proverb_types::Kind::Param(i) if i > 0 => *args.get(i as usize - 1)?,
                    _ => input.ty,
                };
                let ty = input_type(&view, ty, scope.params, site)?;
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
                    input_type(&view, *body.exprs.get(&arg.index())?, scope.params, site)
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
        let mut powers = Tokens::default();
        let mut needs = Tokens::default();
        for (mode, part, takes) in [
            (Mode::Shr, "Power", "&"),
            (Mode::Mut, "PowerMut", "&mut"),
            (Mode::Val, "PowerOwned", ""),
        ] {
            if mode == Mode::Shr || super::needs::modes(c).any(|(m, _)| m == mode) {
                let power = made(part);
                powers.splice(&quote!("type" [power] ": ?Discard + ?Send + std::perm::Fungible;"));
                needs.splice(&quote!([Tokens::literal(takes)] "Self::" [power] ","));
            }
        }
        let mut decl = quote!("trait" [interface] [scope.declarations] "{" [output] [powers] "fn" [invoke] "(" [receiver] [inputs] ") ->" [result] "needs(" [needs] "); }");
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
                let call = quote!([target] "." [invoke] "(" [args] [forward_args] ")");
                let body = match c.child(K::Needs) {
                    Some(needs) => quote!([Tokens::capture(needs, src)] "{" [call] "}"),
                    None => call,
                };
                let forward =
                    quote!("[" [borrow] [target] "," [args] "] |" [forward_params] "|" [body]);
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
