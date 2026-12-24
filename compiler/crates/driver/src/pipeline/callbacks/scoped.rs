//! Closure-typed parameters. Owned state travels in the ordinary callback
//! record. A borrowed capture travels as a separate place parameter for the
//! duration of the call, so the normal alias checker sees every loan.
use super::{Edit, K, Node, Round, Tokens, signature};
use proverb_resolve::{Def, FileId, Resolved};
use proverb_syntax::quote;
use proverb_types::{Body, FnId, Kind, Selected, View};
use std::collections::{HashMap, HashSet};

struct Loan {
    exclusive: bool,
    fact: Option<(Tokens, Tokens)>,
}

/// The functions with a closure-typed parameter, and where each is called.
pub(super) struct Scoped {
    /// In the order of their files.
    declaring: Vec<FnId>,
    /// The calls of these functions, or of the other declaration of one that
    /// a module's specification restates, in the order of the callers.
    calls: HashMap<FnId, Vec<(FnId, u32)>>,
    start: usize,
}

fn closure_parameters<'a>(params: Node<'a>) -> impl Iterator<Item = (usize, Node<'a>, Node<'a>)> {
    params
        .children()
        .filter(|n| n.kind() == K::Param)
        .enumerate()
        .filter_map(|(i, n)| Some((i, n, n.child(K::ClosureType)?)))
}

impl Scoped {
    pub(super) fn new(
        resolved: &Resolved,
        scope: super::Scope<'_>,
        checked: &Selected,
        start: usize,
    ) -> Self {
        let sigs = &checked.sigs;
        let tree = |file: FileId| &resolved.world.file(file).parsed.tree;
        let files = scope.files.iter().filter(|&&file| {
            let mut callbacks = tree(file).root().callbacks();
            callbacks.any(|n| n.kind() == K::ClosureType)
        });
        let files: HashSet<_> = files.collect();
        let functions = scope.functions.iter();
        let mut declaring = (functions.map(|&id| (id, signature(sigs, id))))
            .filter(|(_, f)| !f.logic && !f.erase && files.contains(&f.file))
            .filter(|(_, f)| {
                let params = tree(f.file).node(f.node).child(K::Params);
                params.is_some_and(|ps| closure_parameters(ps).next().is_some())
            })
            .map(|(id, f)| (f.file, id))
            .collect::<Vec<_>>();
        declaring.sort_by_key(|(file, id)| (file.0, id.0));
        let mut calls: HashMap<FnId, Vec<(FnId, u32)>> = HashMap::new();
        for &(_, id) in &declaring {
            let f = signature(sigs, id);
            for id in [Some(id), f.restated_by, f.restates].into_iter().flatten() {
                calls.entry(id).or_default();
            }
        }
        if !declaring.is_empty() {
            for (caller, _, body) in super::bodies(checked) {
                for (&at, call) in &body.calls {
                    if let Some(calls) = calls.get_mut(&call.function) {
                        calls.push((caller, at));
                    }
                }
            }
        }
        Self {
            declaring: declaring.into_iter().map(|(_, id)| id).collect(),
            calls,
            start,
        }
    }

    pub(super) fn declaring(&self) -> &[FnId] {
        &self.declaring
    }

    /// These functions and all their callers.
    pub(super) fn involved(&self) -> HashSet<FnId> {
        let callers = self.calls.values().flatten().map(|&(caller, _)| caller);
        self.declaring.iter().copied().chain(callers).collect()
    }

    pub(super) fn lower(&self, edits: &mut [Vec<Edit>], round: Round<'_>) {
        for &id in &self.declaring {
            self.lower_one(edits, round, id);
        }
    }

    fn lower_one(&self, edits: &mut [Vec<Edit>], round: Round<'_>, id: FnId) -> Option<()> {
        let Round {
            resolved,
            checked,
            names,
            ..
        } = round;
        let sigs = &checked.sigs;
        let f = signature(sigs, id);
        let (file, start) = (f.file, self.start);
        let source = resolved.world.file(file);
        let tree = &source.parsed.tree;
        let item = tree.node(f.node);
        // Expand one parameter per pass. A following parameter then sees
        // the same generic signature as an explicitly generic function.
        let (index, param, ty) = closure_parameters(item.child(K::Params)?).next()?;
        let binding = param.child(K::Ident)?;
        let name = item.child(K::Ident)?;
        // Methods and forwarding functions must agree on a calling
        // convention across independent declarations and implementations.
        let borrowed_input = ty
            .children()
            .any(|p| p.kind() == K::Param && p.child(K::RefType).is_some());
        let argument = |caller: FnId, at: u32| {
            let caller = signature(sigs, caller);
            let args = (resolved.world.file(caller.file).parsed.tree)
                .node(at)
                .child(K::Args)?;
            args.children().filter(|a| !a.is_token()).nth(index)
        };
        let forwarded = (self.calls[&id].iter())
            .any(|&(caller, at)| argument(caller, at).is_some_and(|a| a.kind() == K::PathExpr));
        let uses = &resolved.files[file.0 as usize].uses;
        let mut within = uses.within(item.index()..item.end_index()).iter();
        let indirect = within.any(|u| {
            matches!(u.def,Def::Local(l) if l.decl==binding.index())
                && !(item.index()..u.at).rev().map(|i| tree.node(i)).any(|n| {
                    n.kind() == K::CallExpr
                        && n.children()
                            .next()
                            .is_some_and(|p| p.span() == tree.node(u.at).span())
                })
        });
        let shared = (forwarded || indirect || borrowed_input)
            && f.restated_by.is_none()
            && f.restates.is_none();
        if f.owner.is_some() || f.trait_owner.is_some() || shared {
            if let Some(edit) = proverb_syntax::expansion::closure_parameter(
                tree,
                item,
                &source.input(file),
                |path, binding| {
                    (uses.within(path.index()..path.end_index()).iter())
                        .any(|u| matches!(u.def,Def::Local(l) if l.decl==binding.index()))
                },
            ) {
                edits[file.0 as usize - start].push(edit);
            }
            return None;
        }
        let callee = Signature {
            resolved,
            file,
            site: file,
            item,
            name,
            binding,
            param,
            ty,
        };
        // Spec and implementation share one callback interface. The
        // callable declaration determines the public name and visibility.
        let header = f.restates.map_or(f, |i| signature(&checked.sigs, i));
        let prefix = names.fresh("ProverbFn", header, header.node);
        let (definition, mut declarations) = callee.variant(&prefix, &[], false)?;
        if f.restates.is_some() {
            declarations = Tokens::default();
        }
        let mut calls = [Some(id), f.restated_by, f.restates]
            .into_iter()
            .flatten()
            .flat_map(|id| &self.calls[&id])
            .copied()
            .filter(|&(caller, _)| caller != id)
            .collect::<Vec<_>>();
        calls.sort_by_key(|(caller, at)| (caller.0, *at));
        for (caller, at) in calls {
            let Some(c) = argument(caller, at).filter(|n| n.kind() == K::ClosureExpr) else {
                continue;
            };
            let body = checked.body(caller)?;
            let caller = signature(sigs, caller);
            let call = resolved.world.file(caller.file).parsed.tree.node(at);
            let site = Signature {
                site: caller.file,
                ..callee
            };
            let prefix = format!("{prefix}From{}", names.site(caller, at));
            if let Some((edit, decl)) =
                site.at_call(&prefix, call, c, body, checked, f.restates.is_some())
            {
                declarations.splice(&decl);
                if f.restates.is_none() {
                    edits[caller.file.0 as usize - start].push(edit);
                }
            }
        }
        edits[file.0 as usize - start].push((item.index(), definition, declarations));
        Some(())
    }
}

struct Signature<'a> {
    resolved: &'a Resolved,
    file: FileId,
    site: FileId,
    item: Node<'a>,
    name: Node<'a>,
    binding: Node<'a>,
    param: Node<'a>,
    ty: Node<'a>,
}

impl Signature<'_> {
    // The callee gets a signature for this loan shape. A shared literal
    // fact travels in the contract, never in the executable body.
    fn variant(&self, prefix: &str, loans: &[Loan], written: bool) -> Option<(Tokens, Tokens)> {
        let file = self.resolved.world.file(self.file);
        let src = &file.input(self.file);
        let tree = &file.parsed.tree;
        let callback = Tokens::capture(self.binding, src);
        let function = if loans.is_empty() && !written {
            Tokens::capture(self.name, src)
        } else {
            Tokens::invented(format!("{prefix}Call"), self.name, src)
        };
        let made = |part: String| Tokens::invented(format!("{prefix}{part}"), self.ty, src);
        let interface = made("Interface".into());
        let invoke = Tokens::invented(format!("{prefix}Invoke"), self.binding, src);
        let generic = made("Callback".into());
        // The function's own type parameters, and those of the interface.
        let mut types = Tokens::default();
        let mut interface_types = Tokens::default();
        let mut interface_args = Tokens::default();
        let generics = self.item.child(K::Generics);
        let mut type_args = Tokens::default();
        if let Some(params) = generics {
            let mentioned = self.mentioned(params);
            for param in params.children().filter(|p| !p.is_token()) {
                if param.kind() != K::GenericParam || param.child(K::Eq).is_some() {
                    return None;
                }
                let decl = Tokens::capture(param, src);
                let name = Tokens::capture(param.child(K::Ident)?, src);
                types.splice(&quote!([decl] ","));
                type_args.splice(&quote!([name] ","));
                if mentioned.contains(&param.index()) {
                    interface_types.splice(&quote!([decl] ","));
                    interface_args.splice(&quote!([name] ","));
                }
            }
        }
        // A closure adds anonymous type parameters that cannot be named
        // in the source argument list. A zero-sized argument constrains
        // exactly the written types while the new parameters are inferred.
        let marker = made("Types".into());
        let mut places = if written {
            let witness = Tokens::invented(format!("_{prefix}Types"), self.ty, src);
            quote!("," [witness] ":" [marker] "<" [type_args] ">")
        } else {
            Tokens::default()
        };
        let mut marker_params = Tokens::default();
        if written {
            for param in generics?.children().filter(|n| n.kind() == K::GenericParam) {
                let id = Tokens::capture(param.child(K::Ident)?, src);
                marker_params.splice(&quote!([id] ","));
            }
        }
        let mut inputs = Tokens::default();
        let mut forwards = Tokens::default();
        let mut facts = Tokens::default();
        for (i, loan) in loans.iter().enumerate() {
            let ty = made(format!("T{i}"));
            let place = made(format!("Place{i}"));
            let mode = if loan.exclusive {
                quote!("&mut")
            } else {
                quote!("&")
            };
            let ty = if let Some((primitive, value)) = &loan.fact {
                facts.splice(&quote!("@(" [place] "===" [value] "),"));
                quote!([primitive])
            } else {
                let ty_param = quote!([ty] ",");
                types.splice(&ty_param);
                interface_types.splice(&ty_param);
                interface_args.splice(&ty_param);
                ty
            };
            places.splice(&quote!("," [place] ":" [mode] [ty]));
            inputs.splice(&quote!("," [place] ":" [mode] [ty]));
            forwards.splice(&quote!([mode] [place] ","));
        }
        let parameters = |ts: &Tokens| {
            if ts.is_empty() {
                Tokens::default()
            } else {
                quote!("<" [ts] ">")
            }
        };
        let declarations = parameters(&interface_types);
        let arguments = parameters(&interface_args);
        for (i, p) in self
            .ty
            .children()
            .filter(|p| p.kind() == K::Param)
            .enumerate()
        {
            let ty = Tokens::capture(p.children().find(|n| !n.is_token())?, src);
            let input = Tokens::invented(format!("{prefix}Arg{i}"), p, src);
            inputs.splice(&quote!("," [input] ":" [ty]));
        }
        let result = if self.ty.child(K::Arrow).is_some() {
            Tokens::capture(self.ty.children().last()?, src)
        } else {
            quote!("()")
        };
        let contract = if facts.is_empty() {
            Tokens::default()
        } else {
            quote!("needs(" [facts] ")")
        };
        let end = self
            .item
            .child(K::Block)
            .and_then(|b| b.children().next())
            .or_else(|| self.item.child(K::Semi))?;
        let visibility = self
            .item
            .child(K::Vis)
            .map(|v| Tokens::capture(v, src))
            .unwrap_or_default();
        let marker_decl = if written {
            quote!([visibility] "struct" [marker] "<" [marker_params] "> {}")
        } else {
            Tokens::default()
        };
        let decl = quote!([marker_decl] [visibility] "trait" [interface] [declarations] "{ fn" [invoke] "(&mut self" [inputs] ") ->" [result] [contract] "; }");
        let mut calls = Vec::new();
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        for u in uses.within(self.item.index()..self.item.end_index()) {
            if !matches!(u.def,Def::Local(l) if l.decl==self.binding.index()) {
                continue;
            }
            let call = (self.item.index()..u.at)
                .rev()
                .map(|i| tree.node(i))
                .find(|n| n.kind() == K::CallExpr && n.end_index() > u.at)?;
            let target = call.children().next()?;
            if target.kind() != K::PathExpr || target.span() != tree.node(u.at).span() {
                return None;
            }
            calls.push((u.at, call.child(K::Args)?.children().next()?.index()));
        }
        let expanded = Tokens::capture_with(self.item, src, |at| {
            if at == end.index() && !contract.is_empty() {
                let token = Tokens::capture(end, src);
                return Some(quote!([contract][token]));
            }
            if generics.is_some_and(|g| at == g.index()) {
                return Some(Tokens::default());
            }
            if at == self.name.index() {
                let generic = quote!([generic] ":" [interface] [arguments]);
                let generic = generic.made_for(self.ty, src);
                return Some(quote!([function] "<" [types] [generic] ">"));
            }
            if at == self.param.index() {
                return Some(quote!("mut" [callback] ":" [generic] [places]));
            }
            if calls.iter().any(|&(i, _)| i == at) {
                let target = Tokens::capture(tree.node(at), src);
                return Some(quote!([target] "." [invoke]));
            }
            if calls.iter().any(|&(_, i)| i == at) {
                return Some(quote!("("[forwards]));
            }
            None
        });
        Some((expanded, decl.made_for(self.param, src)))
    }

    /// The type parameters that the closure type mentions, with those that
    /// their bounds mention. The interface has no others: a parameter that
    /// it does not need would bring its bounds, which the arguments of a
    /// changed copy of the function may not meet.
    fn mentioned(&self, params: Node<'_>) -> HashSet<u32> {
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        let mut found = HashSet::new();
        let mut open = vec![self.ty];
        while let Some(part) = open.pop() {
            for u in uses.within(part.index()..part.end_index()) {
                let Def::Local(l) = u.def else { continue };
                let param = params
                    .children()
                    .find(|p| p.child(K::Ident).is_some_and(|name| name.index() == l.decl));
                if let Some(param) = param
                    && found.insert(param.index())
                {
                    open.push(param);
                }
            }
        }
        found
    }

    // Carry a stable literal equality as a checked precondition on both
    // functions. The call site must prove it, and only shared arguments
    // can preserve it across an arbitrary number of invocations.
    fn literal_fact(
        &self,
        name: Node<'_>,
        body: &Body,
        checked: &Selected,
    ) -> Option<(Tokens, Tokens)> {
        let uses = &self.resolved.files[self.site.0 as usize].uses;
        let own = uses.within(name.index()..name.end_index()).first()?;
        let Def::Local(local) = own.def else {
            return None;
        };
        if (uses.within(local.decl..name.index()).iter())
            .any(|u| matches!(u.def,Def::Local(l) if l.decl==local.decl))
        {
            return None;
        }
        let file = self.resolved.world.file(self.site);
        let tree = &file.parsed.tree;
        // A binding of its own, not a part of a larger pattern.
        let pattern = tree.node(local.decl).parent()?;
        let stmt = pattern.parent()?;
        if (pattern.kind(), stmt.kind()) != (K::IdentPat, K::LetStmt) {
            return None;
        }
        let value = stmt.child(K::Lit)?.child(K::Int)?;
        let view = View {
            global: &checked.sigs.interner,
            local: &body.local,
        };
        let Kind::Int(int) = view.kind(body.locals.get(&local.decl)?.ty) else {
            return None;
        };
        Some((
            Tokens::ident(int.name()),
            Tokens::capture(value, &file.input(self.site)),
        ))
    }

    fn at_call(
        &self,
        prefix: &str,
        call: Node<'_>,
        c: Node<'_>,
        body: &Body,
        checked: &Selected,
        implementation: bool,
    ) -> Option<(Edit, Tokens)> {
        let file = self.resolved.world.file(self.site);
        let src = &file.input(self.site);
        let tree = &file.parsed.tree;
        let list = c.child(K::CaptureList);
        let written = super::immediate::written_args(call);
        if written.is_none() && !super::immediate::has_loans(c) {
            return None;
        }
        if super::immediate::arity(self.ty) != super::immediate::arity(c) {
            return None;
        }
        let params = c.child(K::Params)?;
        let mut setup = Tokens::default();
        let mut earlier = Vec::new();
        // Evaluate earlier arguments before taking loans. The aliases
        // must remain live through evaluation of *later* arguments.
        for arg in call
            .child(K::Args)?
            .children()
            .filter(|a| !a.is_token())
            .take_while(|a| a.index() != c.index())
        {
            // A literal with no owned fields has no evaluation effects.
            // Keep it at the call so its parameter types remain available.
            if arg.kind() == K::ClosureExpr
                && arg
                    .child(K::CaptureList)
                    .is_none_or(|list| list.child(K::Capture).is_none())
            {
                continue;
            }
            let tmp = format!("{prefix}Earlier{}", arg.index() - call.index());
            let tmp = Tokens::invented(tmp, arg, src);
            let value = Tokens::capture(arg, src);
            setup.splice(&quote!("let" [tmp] "=" [value] ";"));
            let mode = if arg.kind() != K::RefExpr {
                Tokens::default()
            } else if arg.child(K::Mut).is_some() {
                quote!("&mut")
            } else {
                quote!("&")
            };
            earlier.push((arg.index(), quote!([mode][tmp])));
        }
        let mut owned = Tokens::default();
        let mut receiver_loan = false;
        let mut borrowed = Tokens::default();
        let mut arguments = Tokens::default();
        let mut modes = Vec::new();
        let mut captured = std::collections::HashSet::new();
        if let Some(written) = written {
            let mut marker = super::module_prefix(self.resolved, self.site, self.file)?;
            marker.splice(&Tokens::ident(format!("{prefix}Types")));
            let annotation = Tokens::capture(written, src);
            let witness = Tokens::invented(format!("{prefix}Witness"), written, src);
            setup.splice(&quote!("let" [witness] ":" [marker][annotation] "=" [marker] "{};"));
            arguments.splice(&quote!(","[witness]));
        }
        for entry in list
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|n| n.kind() == K::Capture)
        {
            let name = entry
                .child(K::Ident)
                .or_else(|| entry.child(K::SelfLower))?;
            if !captured.insert(name.text(src)) {
                return None;
            }
            let capture = Tokens::capture(entry, src);
            if entry.child(K::Amp).is_some() {
                receiver_loan |= name.kind() == K::SelfLower;
                let ident = super::capture_name(name, src, prefix);
                let exclusive = entry.child(K::Mut).is_some();
                let fact = if exclusive
                    || self.item.child(K::Needs).is_some()
                    || self.item.child(K::Gives).is_some()
                {
                    None
                } else {
                    self.literal_fact(name, body, checked)
                };
                let alias = format!("{prefix}Alias{}", modes.len());
                let alias = Tokens::invented(alias, entry, src);
                setup.splice(&quote!("let" [alias] "=" [capture] ";"));
                let mode = if exclusive {
                    quote!("&mut")
                } else {
                    quote!("&")
                };
                modes.push(Loan { exclusive, fact });
                borrowed.splice(&quote!([ident] ","));
                arguments.splice(&quote!(","[mode][alias]));
            } else {
                owned.splice(&quote!([capture] ","));
            }
        }
        if modes.is_empty() && written.is_none() {
            return None;
        }
        let (variant, interface) = self.variant(prefix, &modes, written.is_some())?;
        let mut function = super::module_prefix(self.resolved, self.site, self.file)?;
        function.splice(&Tokens::ident(format!("{prefix}Call")));
        let target = call.children().next()?;
        let open = params.children().next()?;
        let literal = Tokens::capture_with(c, src, |at| {
            if receiver_loan && tree.node(at).kind() == K::SelfLower {
                return Some(super::capture_name(tree.node(at), src, prefix));
            }
            if list.is_some_and(|l| at == l.index()) {
                return Some(quote!("[" [owned] "]"));
            }
            if at == open.index() && !modes.is_empty() {
                return Some(quote!("|"[borrowed]));
            }
            None
        });
        let replacement = Tokens::capture_with(call, src, |at| {
            if let Some((_, value)) = earlier.iter().find(|(i, _)| *i == at) {
                return Some(quote!([value]));
            }
            if at == target.index() {
                return Some(quote!([function]));
            }
            if at == c.index() {
                return Some(quote!([literal][arguments]));
            }
            None
        });
        Some((
            (
                call.index(),
                quote!("{" [setup] [replacement] "}"),
                Tokens::default(),
            ),
            if implementation {
                variant
            } else {
                quote!([interface][variant])
            },
        ))
    }
}
