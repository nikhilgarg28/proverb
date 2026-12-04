//! Least closed families, expressed in the existing proof kernel. The layer
//! uses curried handlers and the map changes only checked positive premises.
use super::*;
use traits::instantiate;

struct Local {
    name: String,
    ty: Term,
}
impl Local {
    fn term(&self) -> Term {
        c(&self.name)
    }
}

// Names here are temporary placeholders for generated binders, never constants
// supplied to the kernel. Keep the builder separate from source name resolution.
#[derive(Default)]
struct Bindings(usize);
impl Bindings {
    fn local(&mut self, ty: Term) -> Local {
        let name = format!("$recursive proposition binder {}", self.0);
        self.0 += 1;
        Local { name, ty }
    }
    fn telescope(&mut self, domains: &[Term], prefix: &[Term]) -> Vec<Local> {
        let mut args = prefix.to_vec();
        domains
            .iter()
            .map(|ty| {
                let local = self.local(instantiate(ty, &args, 0));
                args.push(local.term());
                local
            })
            .collect()
    }
}
fn terms(locals: &[Local]) -> Vec<Term> {
    locals.iter().map(Local::term).collect()
}
fn abstract_local(term: Term, name: &str, depth: u32) -> Term {
    match term {
        Term::Constant {
            name: ref n,
            ref levels,
        } if n == name && levels.is_empty() => Term::Bound { index: depth },
        Term::Bound { index } if index >= depth => Term::Bound { index: index + 1 },
        Term::App { r#fn, arg } => app(
            abstract_local(*r#fn, name, depth),
            abstract_local(*arg, name, depth),
        ),
        Term::Lam { domain, body } => lam(
            abstract_local(*domain, name, depth),
            abstract_local(*body, name, depth + 1),
        ),
        Term::Pi { domain, body } => pi(
            abstract_local(*domain, name, depth),
            abstract_local(*body, name, depth + 1),
        ),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(abstract_local(*r#type, name, depth)),
            value: Box::new(abstract_local(*value, name, depth)),
            body: Box::new(abstract_local(*body, name, depth + 1)),
        },
        t => t,
    }
}
fn close(locals: &[Local], body: Term, lambda: bool) -> Term {
    locals.iter().rev().fold(body, |body, local| {
        let body = abstract_local(body, &local.name, 0);
        if lambda {
            lam(local.ty.clone(), body)
        } else {
            pi(local.ty.clone(), body)
        }
    })
}
fn mentions(term: &Term, recursion: u32) -> bool {
    match term {
        Term::Bound { index } => *index == recursion,
        Term::App { r#fn, arg } => mentions(r#fn, recursion) || mentions(arg, recursion),
        Term::Pi { domain, body } | Term::Lam { domain, body } => {
            mentions(domain, recursion) || mentions(body, recursion + 1)
        }
        Term::LetE {
            r#type,
            value,
            body,
        } => {
            mentions(r#type, recursion)
                || mentions(value, recursion)
                || mentions(body, recursion + 1)
        }
        _ => false,
    }
}
fn mapped_shape(term: &Term, recursion: usize, arity: usize) -> bool {
    if !mentions(term, recursion as u32) {
        return true;
    }
    if let Term::Pi { domain, body } = term {
        return !mentions(domain, recursion as u32) && mapped_shape(body, recursion + 1, arity);
    }
    let (head, args) = spine(term);
    if head == &bound(recursion) {
        return args.len() == arity && args.iter().all(|t| !mentions(t, recursion as u32));
    }
    (head == &c("And") || head == &c("Or"))
        && args.len() == 2
        && args.iter().all(|t| mapped_shape(t, recursion, arity))
}

pub(super) fn check_arm(
    cx: &Context<'_>,
    id: ItemId,
    arm: Node<'_>,
    body: Node<'_>,
    domains: &[Term],
    condition: &Term,
    arity: usize,
) -> Result<()> {
    // Check the source positions as well as the lowered terms. A negative
    // occurrence in an unused logical binding cannot disappear in reduction.
    fn is_self(cx: &Context<'_>, id: ItemId, n: Node<'_>) -> bool {
        n.kind() == K::PathExpr
            && n.children()
                .filter(|n| n.kind() == K::PathSeg)
                .last()
                .and_then(|n| n.child(K::Ident))
                .and_then(|n| resolved_at(cx.resolved, cx.file, n.index()))
                == Some(Def::Item(id))
    }
    fn use_of(cx: &Context<'_>, id: ItemId, n: Node<'_>) -> bool {
        if n.is_token() {
            return resolved_at(cx.resolved, cx.file, n.index()) == Some(Def::Item(id));
        }
        n.children().any(|n| use_of(cx, id, n))
    }
    fn check(cx: &Context<'_>, id: ItemId, n: Node<'_>) -> Result<()> {
        if !use_of(cx, id, n) {
            return Ok(());
        }
        let parts = children(n);
        match (n.kind(), parts.as_slice()) {
            (K::Block | K::ExprStmt | K::ParenExpr, [inner]) => check(cx, id, *inner),
            (K::CallExpr, [head, args]) if is_self(cx, id, *head) && !use_of(cx, id, *args) => {
                Ok(())
            }
            (K::PathExpr, _) if is_self(cx, id, n) => Ok(()),
            (K::BinExpr, [left, right]) => {
                let op = n
                    .children()
                    .filter(|c| c.is_token())
                    .map(|c| c.text(cx.text))
                    .collect::<String>();
                match op.as_str() {
                    "&&" | "||" => {
                        check(cx, id, *left)?;
                        check(cx, id, *right)
                    }
                    "==>" if use_of(cx, id, *left) => Err(Box::new(
                        Diagnostic::new(
                            MISMATCH,
                            "a recursive proposition cannot appear in an implication premise",
                            left.span(),
                            "this occurrence is not strictly positive",
                        )
                        .help("put the recursive proof in a positive arm condition"),
                    )),
                    "==>" => check(cx, id, *right),
                    _ => Err(unsupported(
                        n,
                        "this recursive occurrence outside a represented positive premise",
                    )),
                }
            }
            (K::QuantExpr, [params, body])
                if n.child(K::Forall).is_some() && !use_of(cx, id, *params) =>
            {
                check(cx, id, *body)
            }
            _ => Err(unsupported(
                n,
                "this recursive occurrence outside a represented positive premise",
            )),
        }
    }
    if arm.child(K::Params).is_some_and(|n| use_of(cx, id, n))
        || domains
            .iter()
            .enumerate()
            .any(|(i, t)| mentions(t, i as u32))
    {
        return Err(unsupported(arm, "recursion in a proposition witness type"));
    }
    check(cx, id, body)?;
    if !mapped_shape(condition, domains.len(), arity) {
        return Err(unsupported(
            body,
            "this recursive condition's proof transformation",
        ));
    }
    Ok(())
}

fn field(name: String, ty: Term, value: Term, level: u32) -> (Definition, u32) {
    (
        Definition {
            name,
            r#type: ty,
            value,
            opaque_body: false,
        },
        level,
    )
}
fn layer_name(id: ItemId) -> String {
    format!("{} layer", family_name(id))
}
fn map_name(id: ItemId) -> String {
    format!("{} map", family_name(id))
}
fn roll_name(id: ItemId) -> String {
    format!("{} roll", family_name(id))
}
fn observe_name(id: ItemId) -> String {
    format!("{} observe", family_name(id))
}
fn level(cx: &mut Context<'_>, ty: &Term, decl: Node<'_>) -> Result<u32> {
    let t = cx
        .environment
        .infer(ty.clone())
        .map_err(|_| cx.mismatch(decl))?;
    match t.type_() {
        Term::Sort { level } => Ok(*level),
        _ => Err(cx.mismatch(decl)),
    }
}
fn application(family: Term, args: &[Term]) -> Term {
    apps(family, args.iter().cloned())
}
fn local_layer(id: ItemId, family: Term) -> Term {
    app(c(&layer_name(id)), family)
}
fn layer(id: ItemId, family: Term, args: &[Term]) -> Term {
    application(local_layer(id, family), args)
}
fn implication(g: &mut Bindings, params: &[Term], from: Term, to: Term) -> Term {
    let formals = g.telescope(params, &[]);
    let args = terms(&formals);
    close(
        &formals,
        pi(application(from, &args), application(to, &args)),
        false,
    )
}
fn witness_prefix(args: &[Term], family: Term) -> Vec<Term> {
    args.iter().cloned().chain([family]).collect()
}
fn arm_condition(arm: &Arm, prefix: &[Term], witnesses: &[Local]) -> Term {
    instantiate(
        &arm.condition,
        &prefix
            .iter()
            .cloned()
            .chain(terms(witnesses))
            .collect::<Vec<_>>(),
        0,
    )
}
fn handler_types(g: &mut Bindings, arms: &[Arm], prefix: &[Term], goal: Term) -> Vec<Local> {
    arms.iter()
        .map(|arm| {
            let witnesses = g.telescope(&arm.domains, prefix);
            let condition = arm_condition(arm, prefix, &witnesses);
            let ty = close(&witnesses, pi(condition, goal.clone()), false);
            g.local(ty)
        })
        .collect()
}
fn map_condition(
    g: &mut Bindings,
    term: &Term,
    prefix: &[Term],
    rec: usize,
    target: &Term,
    transform: &Term,
    proof: Term,
) -> Term {
    if !mentions(term, rec as u32) {
        return proof;
    }
    let original = |t: &Term| instantiate(t, prefix, 0);
    if let Term::Pi { domain, body } = term {
        let argument = g.local(original(domain));
        let mut extended = prefix.to_vec();
        extended.push(argument.term());
        let mapped = map_condition(
            g,
            body,
            &extended,
            rec + 1,
            target,
            transform,
            app(proof, argument.term()),
        );
        return close(&[argument], mapped, true);
    }
    let (head, args) = spine(term);
    if head == &bound(rec) {
        return app(apps(transform.clone(), args.iter().map(original)), proof);
    }
    // The shape check leaves only these two binary connectives here.
    let mut changed = prefix.to_vec();
    let position = changed.len() - 1 - rec;
    changed[position] = target.clone();
    let input_types = [original(&args[0]), original(&args[1])];
    let output_types = [
        instantiate(&args[0], &changed, 0),
        instantiate(&args[1], &changed, 0),
    ];
    if head == &c("And") {
        let left = apps(
            c("And.left"),
            input_types.iter().cloned().chain([proof.clone()]),
        );
        let right = apps(c("And.right"), input_types.into_iter().chain([proof]));
        let mapped_left = map_condition(g, &args[0], prefix, rec, target, transform, left);
        let mapped_right = map_condition(g, &args[1], prefix, rec, target, transform, right);
        return apps(
            c("And.intro"),
            output_types.into_iter().chain([mapped_left, mapped_right]),
        );
    }
    let branches = input_types
        .iter()
        .cloned()
        .enumerate()
        .map(|(i, ty)| {
            let value = g.local(ty);
            let mapped = map_condition(g, &args[i], prefix, rec, target, transform, value.term());
            let injection = if i == 0 { "Or.inl" } else { "Or.inr" };
            let body = apps(c(injection), output_types.iter().cloned().chain([mapped]));
            close(&[value], body, true)
        })
        .collect::<Vec<_>>();
    let result = apps(c("Or"), output_types);
    apps(
        c("Or.elim"),
        input_types
            .into_iter()
            .chain([result, proof])
            .chain(branches),
    )
}

pub(super) fn definitions(
    cx: &mut Context<'_>,
    id: ItemId,
    params: &[Term],
    family_ty: &Term,
    arms: &[Arm],
    decl: Node<'_>,
) -> Result<Vec<Definition>> {
    let mut g = Bindings::default();
    let prop = Term::Sort { level: 0 };
    let family = c(&family_name(id));
    let family_level = level(cx, family_ty, decl)?;

    let input = g.local(family_ty.clone());
    let formals = g.telescope(params, &[]);
    let args = terms(&formals);
    let goal = g.local(prop.clone());
    let branches = handler_types(
        &mut g,
        arms,
        &witness_prefix(&args, input.term()),
        goal.term(),
    );
    let repr = close(&branches, goal.term(), false);
    let repr = close(&[goal], repr, false);
    let repr = close(&formals, repr, true);
    let layer_ty = pi(family_ty.clone(), family_ty.clone());
    let layer_def = field(
        layer_name(id),
        layer_ty,
        close(&[input], repr, true),
        family_level,
    )
    .0;

    let from = g.local(family_ty.clone());
    let to = g.local(family_ty.clone());
    let transformation = implication(&mut g, params, from.term(), to.term());
    let transform = g.local(transformation);
    let value = g.local(layer(id, from.term(), &args));
    let goal = g.local(prop.clone());
    let incoming = witness_prefix(&args, from.term());
    let outgoing = witness_prefix(&args, to.term());
    let cases = handler_types(&mut g, arms, &outgoing, goal.term());
    let handlers = arms
        .iter()
        .zip(&cases)
        .map(|(arm, case)| {
            let witnesses = g.telescope(&arm.domains, &incoming);
            let condition = g.local(arm_condition(arm, &incoming, &witnesses));
            let mut prefix = incoming.clone();
            prefix.extend(terms(&witnesses));
            let mapped = map_condition(
                &mut g,
                &arm.condition,
                &prefix,
                witnesses.len(),
                &to.term(),
                &transform.term(),
                condition.term(),
            );
            let result = app(apps(case.term(), terms(&witnesses)), mapped);
            close(&witnesses, close(&[condition], result, true), true)
        })
        .collect::<Vec<_>>();
    let run = apps(app(value.term(), goal.term()), handlers);
    let impl_value = close(&cases, run, true);
    let impl_value = close(&[goal], impl_value, true);
    let impl_ty = layer(id, to.term(), &args);
    let impl_ty = close(std::slice::from_ref(&value), impl_ty, false);
    let impl_value = close(&[value], impl_value, true);
    let map_ty = close(&formals, impl_ty, false);
    let map_value = close(&formals, impl_value, true);
    let map_formals = [from, to, transform];
    let map_def = field(
        map_name(id),
        close(&map_formals, map_ty, false),
        close(&map_formals, map_value, true),
        0,
    )
    .0;

    // Least(R) = every family closed under the layer contains R.
    let candidate = g.local(family_ty.clone());
    let closed_ty = implication(
        &mut g,
        params,
        local_layer(id, candidate.term()),
        candidate.term(),
    );
    let closed = g.local(closed_ty);
    let result = application(candidate.term(), &args);
    let encoding = close(&[candidate, closed], result, false);
    let mut fields = vec![field(
        family_name(id),
        family_ty.clone(),
        close(&formals, encoding, true),
        family_level,
    )];

    let input = g.local(layer(id, family.clone(), &args));
    let candidate = g.local(family_ty.clone());
    let checked_step = implication(
        &mut g,
        params,
        local_layer(id, candidate.term()),
        candidate.term(),
    );
    let step = g.local(checked_step);
    let inner_formals = g.telescope(params, &[]);
    let inner_args = terms(&inner_formals);
    let subproof = g.local(application(family.clone(), &inner_args));
    let transformed = close(
        &inner_formals,
        close(
            std::slice::from_ref(&subproof),
            apps(subproof.term(), [candidate.term(), step.term()]),
            true,
        ),
        true,
    );
    let lifted = apps(
        c(&map_name(id)),
        [family.clone(), candidate.term(), transformed],
    );
    let next = app(application(lifted, &args), input.term());
    let next = app(application(step.term(), &args), next);
    let next = close(&[candidate, step], next, true);
    let roll_ty = close(
        &formals,
        close(
            std::slice::from_ref(&input),
            application(family.clone(), &args),
            false,
        ),
        false,
    );
    let roll_value = close(&formals, close(&[input], next, true), true);
    fields.push(field(roll_name(id), roll_ty, roll_value, 0));

    let input = g.local(application(family.clone(), &args));
    let unfolded = local_layer(id, family.clone());
    let closer = apps(
        c(&map_name(id)),
        [unfolded.clone(), family.clone(), c(&roll_name(id))],
    );
    let observed = apps(input.term(), [unfolded, closer]);
    let observe_ty = close(
        &formals,
        close(
            std::slice::from_ref(&input),
            layer(id, family.clone(), &args),
            false,
        ),
        false,
    );
    let observe_value = close(&formals, close(&[input], observed, true), true);
    fields.push(field(observe_name(id), observe_ty, observe_value, 0));

    let prefix = witness_prefix(&args, family.clone());
    for (i, arm) in arms.iter().enumerate() {
        if !cx.traits.proposition_constructors.contains(&(id, i as u32)) {
            continue;
        }
        let mut witnesses = g.telescope(&arm.domains, &prefix);
        let condition = g.local(arm_condition(arm, &prefix, &witnesses));
        witnesses.push(condition);
        let goal = g.local(prop.clone());
        let handlers = handler_types(&mut g, arms, &prefix, goal.term());
        let selected = apps(handlers[i].term(), terms(&witnesses));
        let encoded = close(&[goal], close(&handlers, selected, true), true);
        let ctor = app(application(c(&roll_name(id)), &args), encoded);
        let ty = close(
            &formals,
            close(&witnesses, application(family.clone(), &args), false),
            false,
        );
        let value = close(&formals, close(&witnesses, ctor, true), true);
        fields.push(field(constructor_name(id, i), ty, value, 0));
    }
    let goal = g.local(prop);
    let proof = g.local(application(family, &args));
    let cases = handler_types(&mut g, arms, &prefix, goal.term());
    let view = app(application(c(&observe_name(id)), &args), proof.term());
    let body = apps(app(view, goal.term()), terms(&cases));
    let ty = close(&cases, goal.term(), false);
    let body = close(&cases, body, true);
    let tail = [goal, proof];
    fields.push(field(
        eliminator_name(id),
        close(&formals, close(&tail, ty, false), false),
        close(&formals, close(&tail, body, true), true),
        0,
    ));

    let mut output = vec![layer_def, map_def];
    output.extend(proverb_core::proof_kernel::seal::definitions(
        format!("{} bundle", family_name(id)),
        &fields,
    ));
    Ok(output)
}
