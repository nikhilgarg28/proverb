//! Report invalid capture lists on the user's literal, before replacing
//! it with a record. Place overlap and moves still go through Core.
use super::{K, Node, Tokens, quote, signature};
use proverb_elab::codes::NOT_YET;
use proverb_resolve::{
    Def, FileId, Resolved,
    captures::{self, Error, Mode},
};
use proverb_syntax::Diagnostic;
use proverb_types::{
    Body, FnId, FnSig, Mode as TypeMode, Ty, closure_interface, codes, takes_closure,
};

/// What is wrong with the callbacks of the functions that a round is about.
pub(crate) fn validate(round: super::Round<'_>) -> Vec<(FileId, Diagnostic)> {
    let sigs = &round.checked.sigs;
    let functions = round.scope.functions.iter();
    let functions = functions.map(|&id| (id, signature(sigs, id)));
    let functions = functions
        .filter(|(id, f)| f.restates.is_some() || round.checked.body(*id).is_some())
        .collect::<Vec<_>>();
    let found = proverb_resolve::in_parallel(functions.len(), round.scope.threads, |i| {
        let (id, f) = functions[i];
        validate_function(round, id, f)
    });
    let found = functions.iter().zip(found);
    let found = found.flat_map(|((_, f), diags)| diags.into_iter().map(|d| (f.file, d)));
    found.collect()
}

fn validate_function(round: super::Round<'_>, id: FnId, f: &FnSig) -> Vec<Diagnostic> {
    let super::Round {
        resolved, checked, ..
    } = round;
    let mut diags = Vec::new();
    if f.restates.is_some() {
        diags.extend(proverb_types::closure_restatement(
            resolved,
            &checked.sigs,
            id,
        ));
    }
    if let Some(body) = checked.body(id)
        && !f.logic
        && !f.erase
    {
        let tree = &resolved.world.file(f.file).parsed.tree;
        let source = &resolved.world.file(f.file).text;
        let types = proverb_types::View {
            global: &checked.sigs.interner,
            local: &body.local,
        };
        for (pos, p) in f.params.iter().enumerate() {
            if (super::parameters::declared(resolved, f, pos)
                || takes_closure(&checked.sigs, f, pos))
                && !super::parameters::valid_body(resolved, checked, f, body, pos)
            {
                diags.push(Diagnostic::new(
                    codes::BORROW_AS_VALUE,
                    "a closure parameter cannot escape",
                    tree.node(p.decl).span(),
                    "invoke it or forward it to a closure-typed parameter",
                ));
            }
        }
        let mut literals = Vec::new();
        for (&at, call) in &body.calls {
            let Some(args) = tree.node(at).child(K::Args) else {
                continue;
            };
            let target = signature(&checked.sigs, call.function);
            if target.logic || target.erase {
                continue;
            }
            for c in args.children().filter(|n| n.kind() == K::ClosureExpr) {
                let position = call
                    .callback_inputs
                    .iter()
                    .find(|(_, lit, _)| *lit == c.index());
                if let Some((position, _, inputs)) = position {
                    diags.extend(needs(round, body, target, (*position, inputs), c, source));
                    diags.extend(unread(round, f, body, target, *position, c));
                    diags.extend(names(round, f, target, *position, c));
                }
                let stored = super::parameters::has_loans(c)
                    && call.callback_inputs.iter().any(|(pos, lit, _)| {
                        *lit == c.index()
                            && super::parameters::fits(checked, call, *pos, c)
                            && !takes_closure(&checked.sigs, target, *pos)
                    });
                literals.push((c, stored.then_some(Some(target.name.as_str()))));
            }
        }
        let owner = tree.node(f.node);
        for i in f.node..owner.end_index() {
            let n = tree.node(i);
            if n.kind() == K::ClosureExpr
                && let Some(&ty) = body.exprs.get(&i)
                && matches!(types.kind(ty), proverb_types::Kind::FnPtr(..))
            {
                if let Some(entry) = n.child(K::CaptureList).and_then(|l| l.child(K::Capture)) {
                    diags.push(
                        Diagnostic::new(
                            codes::FN_POINTER,
                            "a function pointer cannot carry a closure environment",
                            entry.span(),
                            "this capture needs storage",
                        )
                        .help("pass a captureless closure or use a generic callback parameter"),
                    );
                }
                if let Some(needs) = n.child(K::Needs) {
                    diags.push(
                        Diagnostic::new(
                            codes::FN_POINTER,
                            "a function pointer cannot say what a closure needs",
                            needs.span(),
                            "a call through a pointer does not supply this",
                        )
                        .help("use a generic parameter with a trait bound for the closure"),
                    );
                }
                if !literals.iter().any(|(lit, _)| lit.index() == i) {
                    literals.push((n, None));
                }
            }
            // A closure bound at a written type that is not a closure type
            // is a proof or a function pointer, which has no capture list.
            let other_type = n.child(K::Colon).is_some() && n.child(K::ClosureType).is_none();
            if n.kind() == K::LetStmt
                && !other_type
                && let Some(c) = n.child(K::ClosureExpr)
                && n.child(K::IdentPat)
                    .and_then(|p| p.child(K::Ident))
                    .is_some_and(|id| body.locals.contains_key(&id.index()))
            {
                let stored = super::parameters::has_loans(c)
                    && super::local::sites(resolved, checked, f, body, n)
                        .is_some_and(|s| s.escapes);
                literals.push((c, stored.then_some(None)));
            }
        }
        // A proof or a function of the logic has no value at run time, so it
        // stores nothing and may name every local (`logic.prop.forall`).
        literals.retain(|(n, _)| {
            !body.exprs.get(&n.index()).is_some_and(|&ty| {
                matches!(
                    (proverb_types::View {
                        global: &checked.sigs.interner,
                        local: &body.local
                    })
                    .kind(ty),
                    proverb_types::Kind::Proof | proverb_types::Kind::Arrow(..)
                )
            })
        });
        literals.sort_by_key(|(n, _)| n.index());
        // Only a call says which method a closure implements.
        let called = |n: u32| {
            let inputs = body.calls.values().flat_map(|c| &c.callback_inputs);
            inputs.into_iter().any(|(_, literal, _)| *literal == n)
        };
        for n in owner.subtree().filter(|n| n.kind() == K::ClosureExpr) {
            if let Some(list) = n.child(K::Generics)
                && !called(n.index())
            {
                diags.push(
                    Diagnostic::new(
                        codes::MISMATCH,
                        "nothing says what the names in angle brackets stand for",
                        list.span(),
                        "these name the parameters of the method that a closure implements",
                    )
                    .help("Pass the closure where a parameter's bound says which trait it implements, or leave them out."),
                );
            }
        }
        for (literal, stored) in literals {
            diags.extend(diagnose(resolved, types, f.file, body, literal, stored));
        }
    }
    diags
}

/// A closure's names for the parameters of its method that do not fit them
/// (`fn.closure.generics`).
fn names(
    round: super::Round<'_>,
    f: &FnSig,
    target: &FnSig,
    position: usize,
    closure: Node<'_>,
) -> Option<Diagnostic> {
    let list = closure.child(K::Generics)?;
    let sigs = &round.checked.sigs;
    let formal = target.params[position].ty;
    let bound = target.bounds.iter().find(|b| b.receiver == formal)?;
    let interface = closure_interface(sigs, bound.interface)?;
    let method = signature(sigs, interface.method);
    let world = &round.resolved.world;
    let text = &world.file(f.file).text;
    let own = &method.generics[method.inherited_generics..];
    let named = list
        .children()
        .filter(|p| matches!(p.kind(), K::GenericParam | K::ConstParam))
        .collect::<Vec<_>>();
    let closure_type = takes_closure(sigs, target, position);
    let declared = |d: Diagnostic| {
        let file = world.file(method.file);
        let name = file.parsed.tree.node(method.node).child(K::Ident);
        match name.filter(|_| !closure_type) {
            Some(name) if method.file == f.file => {
                d.also(name.span(), "what the closure implements")
            }
            Some(name) => d.related(&file.source(), name.span(), "what the closure implements"),
            None => d,
        }
    };
    if let Some(extra) = named.get(own.len()) {
        let why = match own.len() {
            _ if closure_type => "a closure type has no such parameters".to_string(),
            0 => format!("`{}` has no parameter of its own", method.name),
            1 => format!("`{}` has one parameter of its own", method.name),
            n => format!("`{}` has {n} parameters of its own", method.name),
        };
        let name = extra.child(K::Ident)?;
        return Some(declared(Diagnostic::new(
            codes::WRONG_COUNT,
            format!("`{}` stands for nothing", name.text(text)),
            name.span(),
            why,
        )));
    }
    if let Some(missing) = own.get(named.len()) {
        return Some(declared(
            Diagnostic::new(
                codes::WRONG_COUNT,
                format!("this closure leaves out `{}`", missing.name),
                list.span(),
                match own.len() {
                    1 => format!("`{}` has one parameter of its own", method.name),
                    n => format!("`{}` has {n} parameters of its own", method.name),
                },
            )
            .help("Name all of them in order, or none."),
        ));
    }
    let uses = &round.resolved.files[f.file.0 as usize].uses;
    for (parameter, given) in own.iter().zip(named) {
        let name = given.child(K::Ident)?;
        let Some(item) = parameter.opaque_index else {
            return Some(
                Diagnostic::new(
                    codes::MISMATCH,
                    format!(
                        "a closure cannot name the parameter `{}` of `{}` yet",
                        parameter.name, method.name
                    ),
                    name.span(),
                    "this stands for a type or a constant",
                )
                .help("Implement the trait for a struct of your own."),
            );
        };
        let Some(bounds) = given.child(K::Bounds) else {
            continue;
        };
        let inside = bounds.index()..bounds.end_index();
        let same = uses.within(inside).last().map(|u| u.def) == Some(Def::Item(item));
        if !same || bounds.children().filter(|b| b.kind() == K::Bound).count() != 1 {
            let expected = &world.item(item).name;
            return Some(declared(Diagnostic::new(
                codes::MISMATCH,
                format!("`{}` has another bound", name.text(text)),
                bounds.span(),
                format!("`{}` states `{expected}` for it", method.name),
            )));
        }
    }
    None
}

/// The part of a closure's body that has no reading in the logic, where the
/// closure stands for a trait with a function of the logic that says what it
/// answers (`fn.closure.function`).
fn unread(
    round: super::Round<'_>,
    f: &FnSig,
    body: &Body,
    target: &FnSig,
    position: usize,
    closure: Node<'_>,
) -> Option<Diagnostic> {
    let sigs = &round.checked.sigs;
    let formal = target.params[position].ty;
    let bound = target.bounds.iter().find(|b| b.receiver == formal)?;
    closure_interface(sigs, bound.interface)?.answer?;
    let world = &round.resolved.world;
    let site = super::Site {
        resolved: round.resolved,
        file: f.file,
    };
    let context = super::logic::Context {
        site,
        sigs,
        body,
        view: proverb_types::View {
            global: &sigs.interner,
            local: &body.local,
        },
        src: &world.file(f.file).input(f.file),
        generics: &f.generics,
    };
    let expr = closure.children().last()?;
    // A capture is a field of the closure there.
    let inside = closure.index()..closure.end_index();
    let tree = &world.file(f.file).parsed.tree;
    let captured = body.locals.keys().filter(|&at| !inside.contains(at));
    let captured = captured.map(|&at| {
        let name = Tokens::capture(tree.node(at), context.src);
        (at, quote!("captured."[name]))
    });
    let read = context.proposition(expr, &captured.collect());
    let name = &world.item(bound.interface).name;
    read.err().map(|e| e.report(name))
}

/// The entries of a closure's `needs` that the function it is passed to
/// cannot have supplied (`fn.closure.needs.type`, `fn.closure.needs.lent`).
fn needs(
    round: super::Round<'_>,
    body: &Body,
    target: &FnSig,
    (position, inputs): (usize, &[Ty]),
    closure: Node<'_>,
    source: &proverb_syntax::SourceText,
) -> Vec<Diagnostic> {
    let sigs = &round.checked.sigs;
    let shown = |mode| match mode {
        TypeMode::Val => "by value",
        TypeMode::Shr => "by `&`",
        TypeMode::Mut => "by `&mut`",
    };
    let modes = super::needs::modes(closure);
    if takes_closure(sigs, target, position) {
        let owned = modes.filter(|&(mode, _)| mode == TypeMode::Val);
        let refused = owned.map(|(_, entry)| {
            Diagnostic::new(
                codes::WRONG_MODE,
                format!(
                    "`{}` can call this closure many times, so it cannot need a value",
                    target.name
                ),
                entry.span(),
                "taken by value",
            )
            .help("Need it by `&` or `&mut`.")
        });
        return refused.collect();
    }
    let formal = target.params[position].ty;
    let bound = target.bounds.iter().find(|b| b.receiver == formal);
    let interface = bound.and_then(|b| Some((b.interface, closure_interface(sigs, b.interface)?)));
    let Some((interface, declared)) = interface else {
        return Vec::new();
    };
    let method = &sigs.fns[declared.method.0 as usize];
    let view = proverb_types::View {
        global: &sigs.interner,
        local: &body.local,
    };
    let own = method.generics.len() - method.inherited_generics;
    let keys = super::needs::keys(closure, own);
    let (members, _) = super::needs::members(&view, interface, method);
    let name = &round.resolved.world.item(interface).name;
    let mut given = Vec::new();
    let refused = modes.filter_map(|(mode, entry)| {
        // what the method itself is given
        let written = entry.children().find(|n| n.kind().is_type_node())?;
        let written = super::needs::mode_of(written)?.1;
        let ty = body.exprs.get(&written.index());
        let repeated =
            ty.and_then(|&ty| super::needs::repeated(&view, method, inputs, &keys, mode, ty));
        if let Some(of_method) = repeated {
            let first = given.iter().find(|(e, _)| *e == of_method);
            let twice = first.map(|&(_, first)| {
                Diagnostic::new(
                    codes::WRONG_COUNT,
                    format!("`{}` is listed twice", written.text(source)),
                    entry.span(),
                    format!("`{name}::{}` is given one", method.name),
                )
                .also(first, "the first")
            });
            given.push((of_method, entry.span()));
            return twice;
        }
        let what = match members.iter().filter(|m| m.mode == mode).count() {
            0 => "nothing",
            1 => return None,
            _ => "more than one type",
        };
        let message = format!(
            "`{name}::{}` takes {what} {} for its closure",
            method.name,
            shown(mode)
        );
        let d = Diagnostic::new(
            codes::WRONG_MODE,
            message,
            entry.span(),
            format!("no call supplies `{}`", entry.text(source)),
        );
        let other = members.iter().find(|m| m.mode != mode);
        Some(d.help(match other {
            Some(other) => format!("It takes what the closure needs {}.", shown(other.mode)),
            None => "Capture what the closure uses, or pass it as an argument.".to_owned(),
        }))
    });
    refused.collect()
}

/// `stored` tells of a closure that is kept, and by which function.
fn diagnose(
    r: &Resolved,
    types: proverb_types::View<'_>,
    file: FileId,
    body: &Body,
    literal: Node<'_>,
    stored: Option<Option<&str>>,
) -> Option<Diagnostic> {
    let source = r.world.file(file);
    let tree = &source.parsed.tree;
    let src = &source.text;
    let inside = literal.index()..literal.end_index();
    let params = literal.child(K::Params)?;
    let names = params
        .children()
        .filter_map(|p| p.child(K::IdentPat)?.child(K::Ident))
        .map(|n| n.text(src))
        .collect::<Vec<_>>();
    let uses = &r.files[file.0 as usize].uses;
    // The keys of `using` blocks are not listed.
    let reads = (uses.within(inside.clone()).iter())
        .filter_map(|u| match u.def {
            Def::Local(l)
                if !inside.contains(&l.decl)
                    && body.locals.contains_key(&l.decl)
                    && !super::parameters::is_key(tree, l.decl) =>
            {
                Some((u.at, l.decl))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let entries = captures::resolve(
        literal,
        src,
        |name| {
            let (_, id) = reads
                .iter()
                .find(|(at, _)| *at < params.index() && tree.node(*at).text(src) == name)?;
            Some((*id, body.locals.get(id)?.mutable))
        },
        |name| names.contains(&name),
        reads.iter().copied(),
    );
    let error = |code, at, msg: &str, label: &str, help: &str| {
        let n = tree.node(at);
        Some(
            Diagnostic::new(code, format!("{} `{}`", msg, n.text(src)), n.span(), label).help(help),
        )
    };
    let entries = match entries {
        Err(Error::Duplicate(at)) => {
            return error(
                codes::WRONG_MODE,
                at,
                "duplicate capture of",
                "already listed",
                "List each binding once.",
            );
        }
        Err(Error::ParameterConflict(at)) => {
            return error(
                codes::WRONG_MODE,
                at,
                "a closure parameter has the same name as capture",
                "conflicting names",
                "Rename the parameter.",
            );
        }
        Err(Error::UnlistedRead(at)) => {
            return error(
                codes::NOT_A_VALUE,
                at,
                "this closure has not captured",
                "used here",
                "List the binding in the capture list before the parameter bars. Use an owned capture for a stored callback.",
            );
        }
        Err(Error::ImmutablePlace(at)) => {
            return error(
                codes::NOT_MUTABLE,
                at,
                "cannot borrow this immutable binding exclusively",
                "exclusive capture",
                "Declare the binding mutable or capture it by shared borrow.",
            );
        }
        Err(_) => return None,
        Ok(entries) => entries,
    };
    if let Some(d) = facts(r, types, file, body, &entries) {
        return Some(d);
    }
    for entry in entries {
        if let Some(keeper) = stored
            && matches!(entry.mode, Mode::Shared | Mode::Exclusive)
        {
            let msg = match keeper {
                Some(name) => format!("`{name}` cannot keep a closure with a borrowed capture of"),
                None => "a stored closure cannot have a borrowed capture of".to_owned(),
            };
            let name = tree.node(entry.token).text(src);
            let (lend, capture, open) = if entry.mode == Mode::Exclusive {
                ("lend_mut", "mut handle", "&mut handle.deref_mut()")
            } else {
                ("lend", "handle", "&handle.deref()")
            };
            let help = if entry.declaration.is_some() {
                format!(
                    "lend `{name}` while the closure is in use, with `using<k> {name}.{lend}() as handle {{ .. }}`. Capture `[{capture}]`, write `needs(&Alive<k>)` after the parameters, and begin the body with `let {name} = {open};`."
                )
            } else {
                "Use the value in a `for` loop around this step, or pass the closure to a function that calls it and does not keep it.".to_owned()
            };
            return error(
                codes::BORROW_AS_VALUE,
                entry.token,
                &msg,
                "a borrow cannot be stored",
                &help,
            );
        }
        if !matches!(entry.mode, Mode::Owned | Mode::Shared) {
            continue;
        }
        for i in inside.clone() {
            let n = tree.node(i);
            if n.kind() != K::AssignExpr {
                continue;
            }
            let lhs = n.children().next()?;
            if lhs.kind() != K::PathExpr {
                continue;
            }
            if let Some(&(at, _)) = reads.iter().find(|(at, id)| {
                Some(*id) == entry.declaration && (lhs.index()..lhs.end_index()).contains(at)
            }) {
                return if entry.mode == Mode::Shared {
                    error(
                        codes::NOT_MUTABLE,
                        at,
                        "cannot assign through a shared borrow of",
                        "shared capture",
                        "Use an exclusive capture to update the original binding.",
                    )
                } else {
                    error(
                        codes::NOT_MUTABLE,
                        at,
                        "cannot assign to immutable capture",
                        "immutable capture",
                        "Use a mut capture to update private state.",
                    )
                };
            }
        }
    }
    None
}

/// What is wrong with the facts that a closure lists (`fn.capture.about`,
/// `fn.capture.fact`).
fn facts(
    r: &Resolved,
    types: proverb_types::View<'_>,
    file: FileId,
    body: &Body,
    entries: &[captures::Capture],
) -> Option<Diagnostic> {
    let source = r.world.file(file);
    let node = |at| source.parsed.tree.node(at);
    let text = |at| node(at).text(&source.text);
    for (place, &entry) in entries.iter().enumerate() {
        let Some(fact) = super::facts::of(r, file, types, body, entry) else {
            continue;
        };
        let at = node(entry.token).span();
        if entry.mode != Mode::Owned {
            let d = Diagnostic::new(
                codes::WRONG_MODE,
                "a closure lists a proof by itself, without a mode",
                at,
                "this is a proof",
            );
            return Some(d.help("Proofs are copied. Remove what is before it."));
        }
        let Ok(fact) = fact else {
            let message = format!(
                "the compiler cannot yet tell what `{}` proves in a closure's list",
                text(entry.token)
            );
            let d = Diagnostic::new(NOT_YET, message, at, "its proposition is not written");
            return Some(d.help("Give it a type where it is declared, `let h: @(..)`, or list the proposition itself, `@(..)`."));
        };
        for &(mention, local) in &fact.mentions {
            let listed = entries.iter().position(|e| e.declaration == Some(local));
            let name = text(mention);
            let (message, label, help) = match listed {
                Some(at) if matches!(entries[at].mode, Mode::MutableOwned | Mode::Exclusive) => (
                    format!("the closure can change `{name}`, so it cannot list a fact about it"),
                    "this could stop being true",
                    "Establish the fact inside the closure, after the last change.".to_owned(),
                ),
                Some(at) if at < place => continue,
                Some(_) => (
                    format!("the closure lists `{name}` after a fact about it"),
                    "this fact is listed too early",
                    format!("List `{name}` before the fact."),
                ),
                None => (
                    format!("this fact is about `{name}`, which the closure does not list"),
                    "a fact about an unlisted local",
                    format!("List `{name}` before the fact, by value or by shared borrow."),
                ),
            };
            let d = Diagnostic::new(codes::WRONG_MODE, message, at, label);
            return Some(d.help(help));
        }
    }
    None
}
