//! Closure-typed parameters. Owned state travels in the ordinary callback
//! record. A borrowed capture travels as a separate place parameter for the
//! duration of the call, so the normal alias checker sees every loan.
use super::{Edit, K, Node, Tokens};
use proverb_resolve::{Def, FileId, Resolved};
use proverb_syntax::quote;
use proverb_types::{Body, Checked, GenericKind, Kind, View};

struct Loan {
    exclusive: bool,
    fact: Option<(Tokens, Tokens)>,
}

pub(super) fn lower(edits: &mut [Vec<Edit>], resolved: &Resolved, checked: &Checked, file: FileId) {
    let source = resolved.world.file(file);
    let tree = &source.parsed.tree;
    let start = resolved.world.files.len() - edits.len();
    for (id, f) in checked.sigs.fns.iter().enumerate() {
        if f.file != file || f.logic || f.erase {
            continue;
        }
        let item = tree.node(f.node);
        let Some(params) = item.child(K::Params) else {
            continue;
        };
        let typed = params
            .children()
            .filter(|n| n.kind() == K::Param)
            .enumerate()
            .filter_map(|(i, n)| Some((i, n, n.child(K::ClosureType)?)))
            .collect::<Vec<_>>();
        // Expand one parameter per pass. A following parameter then sees
        // the same generic signature as an explicitly generic function.
        let Some((index, param, ty)) = typed.first() else {
            continue;
        };
        let Some(binding) = param.child(K::Ident) else {
            continue;
        };
        let Some(name) = item.child(K::Ident) else {
            continue;
        };
        // Methods and forwarding functions must agree on a calling
        // convention across independent declarations and implementations.
        let borrowed_input = ty
            .children()
            .any(|p| p.kind() == K::Param && p.child(K::RefType).is_some());
        let forwarded = checked
            .sigs
            .fns
            .iter()
            .zip(&checked.bodies)
            .any(|(caller, b)| {
                let tree = &resolved.world.file(caller.file).parsed.tree;
                b.as_ref().is_some_and(|b| {
                    b.calls.iter().any(|(&at, c)| {
                        c.function.0 as usize == id
                            && tree
                                .node(at)
                                .child(K::Args)
                                .and_then(|a| a.children().filter(|p| !p.is_token()).nth(*index))
                                .is_some_and(|a| a.kind() == K::PathExpr)
                    })
                })
            });
        let indirect = resolved.files[file.0 as usize].uses.iter().any(|u| {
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
        // A private interface would take the function's logical parameters,
        // and its `Needs` would then depend on them. Those of `std::ops`
        // take only types.
        let indexed = f.generics.iter().any(|g| g.kind != GenericKind::Type);
        if f.owner.is_some() || f.trait_owner.is_some() || shared || indexed {
            if let Some(edit) = proverb_syntax::expansion::closure_parameter(
                tree,
                item,
                &source.text,
                |path, binding| {
                    resolved.files[file.0 as usize].uses.iter().any(|u| {
                        (path.index()..path.end_index()).contains(&u.at)
                            && matches!(u.def,Def::Local(l) if l.decl==binding.index())
                    })
                },
            ) {
                edits[file.0 as usize - start].push(edit);
            }
            continue;
        }
        let signature = Signature {
            resolved,
            file,
            site: file,
            item,
            name,
            binding,
            param: *param,
            ty: *ty,
        };
        // Spec and implementation share one callback interface. The
        // callable declaration determines the public name and visibility.
        let header = f.restates.map_or(f, |i| &checked.sigs.fns[i.0 as usize]);
        let mut prefix = format!("ProverbFn{}At{}", header.file.0, header.node);
        while resolved.world.file(header.file).text.contains(&prefix) {
            prefix.push('_');
        }
        let Some((definition, mut declarations)) = signature.variant(&prefix, &[], false) else {
            continue;
        };
        if f.restates.is_some() {
            declarations = Tokens::default();
        }
        for (caller, body) in checked.sigs.fns.iter().zip(&checked.bodies) {
            if (caller.file.0 as usize) < start
                || caller.logic
                || caller.erase
                || (caller.file == file && caller.node == item.index())
            {
                continue;
            }
            let Some(body) = body else { continue };
            let mut calls = body
                .calls
                .iter()
                .filter(|(_, c)| {
                    c.function.0 as usize == id
                        || Some(c.function) == f.restated_by
                        || Some(c.function) == f.restates
                })
                .collect::<Vec<_>>();
            calls.sort_by_key(|(at, _)| **at);
            for (&at, _) in calls {
                let call = resolved.world.file(caller.file).parsed.tree.node(at);
                let Some(args) = call.child(K::Args) else {
                    continue;
                };
                let Some(c) = args
                    .children()
                    .filter(|n| !n.is_token())
                    .nth(*index)
                    .filter(|n| n.kind() == K::ClosureExpr)
                else {
                    continue;
                };
                let site = Signature {
                    site: caller.file,
                    ..signature
                };
                if let Some((edit, decl)) =
                    site.at_call(&prefix, call, c, body, checked, f.restates.is_some())
                {
                    declarations.splice(&decl);
                    if f.restates.is_none() {
                        edits[caller.file.0 as usize - start].push(edit);
                    }
                }
            }
        }
        edits[file.0 as usize - start].push((item.index(), definition, declarations));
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
        let src = &file.text;
        let tree = &file.parsed.tree;
        let callback = Tokens::capture(self.binding, src);
        let function = if loans.is_empty() && !written {
            Tokens::capture(self.name, src)
        } else {
            Tokens::ident(format!("{prefix}Call"))
        };
        let interface = Tokens::ident(format!("{prefix}Interface"));
        let generic = Tokens::ident(format!("{prefix}Callback"));
        let mut types = Tokens::default();
        let generics = self.item.child(K::Generics);
        let mut type_args = Tokens::default();
        if let Some(params) = generics {
            for param in params.children().filter(|p| !p.is_token()) {
                if param.kind() != K::GenericParam || param.child(K::Eq).is_some() {
                    return None;
                }
                let decl = Tokens::capture(param, src);
                let name = Tokens::capture(param.child(K::Ident)?, src);
                types.splice(&quote!([decl] ","));
                type_args.splice(&quote!([name] ","));
            }
        }
        // A closure adds anonymous type parameters that cannot be named
        // in the source argument list. A zero-sized argument constrains
        // exactly the written types while the new parameters are inferred.
        let marker = Tokens::ident(format!("{prefix}Types"));
        let mut places = if written {
            let witness = Tokens::ident(format!("_{prefix}Types"));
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
            let ty = Tokens::ident(format!("{prefix}T{i}"));
            let place = Tokens::ident(format!("{prefix}Place{i}"));
            let mode = if loan.exclusive {
                quote!("&mut")
            } else {
                quote!("&")
            };
            let ty = if let Some((primitive, value)) = &loan.fact {
                facts.splice(&quote!("@(" [place] "===" [value] "),"));
                quote!([primitive])
            } else {
                types.splice(&quote!([ty] ","));
                type_args.splice(&quote!([ty] ","));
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
        let declarations = parameters(&types);
        let arguments = parameters(&type_args);
        for (i, p) in self
            .ty
            .children()
            .filter(|p| p.kind() == K::Param)
            .enumerate()
        {
            let ty = Tokens::capture(p.children().find(|n| !n.is_token())?, src);
            let input = Tokens::ident(format!("{prefix}Arg{i}"));
            inputs.splice(&quote!("," [input] ":" [ty]));
        }
        let result = if self.ty.child(K::Arrow).is_some() {
            Tokens::capture(self.ty.children().last()?, src)
        } else {
            quote!("()")
        };
        // The facts precede what the closure borrows from where it is written.
        let contract = quote!("needs(" [facts] "&Self::Needs)");
        let (needs_at, mut needs) =
            proverb_syntax::expansion::borrow_needs(self.item, src, &generic)?;
        if !facts.is_empty() {
            let next = Tokens::capture(tree.node(needs_at), src);
            needs = quote!("needs(" [facts] "&" [generic] "::Needs)" [next]);
        }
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
        let decl = quote!([marker_decl] [visibility] "trait" [interface] [declarations] "{ type Needs: ?Discard + ::std::perm::Fungible; fn invoke(&mut self" [inputs] ") ->" [result] [contract] "; }");
        let mut calls = Vec::new();
        for u in &self.resolved.files[self.file.0 as usize].uses {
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
            if at == needs_at {
                return Some(quote!([needs]));
            }
            if generics.is_some_and(|g| at == g.index()) {
                return Some(Tokens::default());
            }
            if at == self.name.index() {
                return Some(
                    quote!([function] "<" [types] [generic] ":" [interface] [arguments] ">"),
                );
            }
            if at == self.param.index() {
                return Some(quote!("mut" [callback] ":" [generic] [places]));
            }
            if calls.iter().any(|&(i, _)| i == at) {
                return Some(quote!([callback] ".invoke"));
            }
            if calls.iter().any(|&(_, i)| i == at) {
                return Some(quote!("("[forwards]));
            }
            None
        });
        Some((expanded, decl))
    }

    // Carry a stable literal equality as a checked precondition on both
    // functions. The call site must prove it, and only shared arguments
    // can preserve it across an arbitrary number of invocations.
    fn literal_fact(
        &self,
        name: Node<'_>,
        body: &Body,
        checked: &Checked,
    ) -> Option<(Tokens, Tokens)> {
        let uses = &self.resolved.files[self.site.0 as usize].uses;
        let Def::Local(local) = uses.iter().find(|u| u.at == name.index())?.def else {
            return None;
        };
        if uses
            .iter()
            .any(|u| u.at < name.index() && matches!(u.def,Def::Local(l) if l.decl==local.decl))
        {
            return None;
        }
        let file = self.resolved.world.file(self.site);
        let tree = &file.parsed.tree;
        let stmt = (0..local.decl)
            .rev()
            .map(|i| tree.node(i))
            .find(|s| s.kind() == K::LetStmt && s.end_index() > local.decl)?;
        if stmt.child(K::IdentPat)?.child(K::Ident)?.index() != local.decl {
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
            Tokens::capture(value, &file.text),
        ))
    }

    fn at_call(
        &self,
        prefix: &str,
        call: Node<'_>,
        c: Node<'_>,
        body: &Body,
        checked: &Checked,
        implementation: bool,
    ) -> Option<(Edit, Tokens)> {
        let file = self.resolved.world.file(self.site);
        let src = &file.text;
        let tree = &file.parsed.tree;
        let list = c.child(K::CaptureList);
        let written = super::immediate::written_args(call);
        if written.is_none() && !super::immediate::has_loans(c) {
            return None;
        }
        let params = c.child(K::Params)?;
        let prefix = format!("{prefix}From{}At{}", self.site.0, call.index());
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
            let tmp = Tokens::ident(format!("{prefix}Earlier{}", arg.index()));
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
        let mut names = std::collections::HashSet::new();
        if let Some(written) = written {
            let mut marker = super::module_prefix(self.resolved, self.site, self.file)?;
            marker.splice(&Tokens::ident(format!("{prefix}Types")));
            let annotation = Tokens::capture(written, src);
            let witness = Tokens::ident(format!("{prefix}Witness"));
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
            if !names.insert(name.text(src)) {
                return None;
            }
            let capture = Tokens::capture(entry, src);
            if entry.child(K::Amp).is_some() {
                receiver_loan |= name.kind() == K::SelfLower;
                let ident = super::capture_name(name, src);
                let exclusive = entry.child(K::Mut).is_some();
                let fact = if exclusive
                    || self.item.child(K::Needs).is_some()
                    || self.item.child(K::Gives).is_some()
                {
                    None
                } else {
                    self.literal_fact(name, body, checked)
                };
                let alias = Tokens::ident(format!("{prefix}Alias{}", modes.len()));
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
        let (variant, interface) = self.variant(&prefix, &modes, written.is_some())?;
        let mut function = super::module_prefix(self.resolved, self.site, self.file)?;
        function.splice(&Tokens::ident(format!("{prefix}Call")));
        let target = call.children().next()?;
        let open = params.children().next()?;
        let literal = Tokens::capture_with(c, src, |at| {
            if receiver_loan && tree.node(at).kind() == K::SelfLower {
                return Some(super::capture_name(tree.node(at), src));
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
