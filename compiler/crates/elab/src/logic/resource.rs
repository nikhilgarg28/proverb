//! Typed source resource helpers share Core's model and witness telescope.

use super::*;
use proverb_core::{
    CallTarget, FnDecl, GenericFnDecl, LArg, Linkage, Mode, Operand, Program, Stmt, TokenContract,
    TokenParam, TokenStep, TokenType, Ty,
};
use proverb_types::{FnSig, GenericKind, Kind, Std};

fn token_path(resolved: &Resolved, file: FileId, path: Node<'_>) -> bool {
    path.kind() == K::PathType
        && path.children().filter(|n| n.kind() == K::PathSeg).last()
            .and_then(|s| s.child(K::Ident))
            .and_then(|name| resolved_at(resolved, file, name.index()))
            .is_some_and(|def| matches!(def, Def::Item(id) if resolved.world.is_std_item(id, "perm", "Token")))
}

fn token(checked: &Checked, ty: proverb_types::Ty) -> bool {
    matches!(
        checked.sigs.interner.global_kind(ty),
        Kind::Std(Std::Token, _)
    )
}

fn path(item: Node<'_>) -> Option<Node<'_>> {
    item.child(K::PathType)
        .or_else(|| item.child(K::RefType)?.child(K::PathType))
}

pub(crate) fn is_token_step(resolved: &Resolved, checked: &Checked, f: &FnSig) -> bool {
    f.resource_step
        && (token(checked, f.ret)
            || f.params.iter().any(|p| token(checked, p.ty))
            || resolved
                .world
                .file(f.file)
                .parsed
                .tree
                .node(f.node)
                .child(K::Needs)
                .into_iter()
                .flat_map(children)
                .filter_map(path)
                .any(|p| token_path(resolved, f.file, p)))
}

fn unit(checked: &Checked, ty: proverb_types::Ty) -> bool {
    matches!(checked.sigs.interner.global_kind(ty), Kind::Tuple(list)
        if checked.sigs.interner.global_list(list).is_empty())
}

fn mode(mode: proverb_types::Mode) -> Mode {
    match mode {
        proverb_types::Mode::Val => Mode::Val,
        proverb_types::Mode::Shr => Mode::Shr,
        proverb_types::Mode::Mut => Mode::Mut,
    }
}

fn carrier(cx: &Context<'_>, receiver: &Receiver) -> Option<Ty> {
    match receiver {
        Receiver::Local(decl) => Some(Ty::Param(
            cx.scope()?
                .generics
                .iter()
                .find(|p| p.decl == *decl && p.kind == GenericKind::Type)?
                .name
                .clone(),
        )),
        Receiver::Applied(item, arguments) => Some(Ty::Apply(
            cx.names.items.get(item)?.clone(),
            arguments
                .iter()
                .map(|r| carrier(cx, r))
                .collect::<Option<_>>()?,
            vec![],
        )),
        Receiver::Builtin(id) => match proverb_resolve::names::BUILTIN[*id as usize].0 {
            "usize" => Some(Ty::TargetInt(
                cx.checked.sigs.target.pointer_width.bits(),
                false,
            )),
            "isize" => Some(Ty::TargetInt(
                cx.checked.sigs.target.pointer_width.bits(),
                true,
            )),
            _ => cx.traits.snapshot_receiver_type(receiver),
        },
        _ => cx.traits.snapshot_receiver_type(receiver),
    }
}

fn token_type(cx: &mut Context<'_>, path: Node<'_>) -> Result<TokenType> {
    let args = path
        .children()
        .filter(|n| n.kind() == K::PathSeg)
        .last()
        .and_then(|s| s.child(K::GenericArgs))
        .map(children)
        .unwrap_or_default();
    let [resource] = args.as_slice() else {
        return Err(unsupported(path, "a token without one resource type"));
    };
    let indices = path.child(K::ValueArgs).map(children).unwrap_or_default();
    let [location, contribution] = indices.as_slice() else {
        return Err(unsupported(
            path,
            "a token without location and contribution indices",
        ));
    };
    let receiver = cx.traits.receiver(cx, *resource)?;
    let resource_trait = cx
        .traits
        .interfaces
        .keys()
        .copied()
        .find(|id| cx.resolved.world.is_std_item(*id, "perm", "Resource"))
        .ok_or_else(|| unsupported(*resource, "a token carrier without checked Resource laws"))?;
    cx.traits
        .witness(cx, &receiver, resource_trait, *resource)?;
    let carrier = carrier(cx, &receiver)
        .ok_or_else(|| unsupported(*resource, "this ordinary token carrier type"))?;
    let model = cx.ty(*resource)?;
    let loc = cx
        .names
        .logical_types
        .iter()
        .find_map(|(id, name)| {
            cx.resolved
                .world
                .is_std_item(*id, "perm", "Loc")
                .then_some(name)
        })
        .ok_or_else(|| unsupported(path, "a token whose location type is unavailable"))?;
    let location = cx.logical_value(*location, &app(c(loc), model.clone()), *location)?;
    let contribution = cx.logical_value(*contribution, &model, *contribution)?;
    Ok(TokenType {
        carrier,
        location,
        contribution,
    })
}

type Bindings = BTreeMap<u32, String>;

fn argument(cx: &Context<'_>, mut value: Node<'_>, mode: Mode, bound: &Bindings) -> Result<String> {
    if value.kind() == K::RefExpr {
        if mode != Mode::Shr || value.child(K::Mut).is_some() {
            return Err(cx.mismatch(value));
        }
        value = one(value)?;
    }
    let mut segments = value.children().filter(|n| n.kind() == K::PathSeg);
    if value.kind() == K::PathExpr
        && let Some(segment) = segments.next()
        && segments.next().is_none()
        && let Some(name) = segment.child(K::Ident)
        && let Some(Def::Local(local)) = resolved_at(cx.resolved, cx.file, name.index())
        && let Some(name) = bound.get(&local.decl)
    {
        return Ok(name.clone());
    }
    Err(unsupported(
        value,
        "a token argument other than a named binding",
    ))
}

fn needs(node: Node<'_>) -> Vec<Node<'_>> {
    node.child(K::Needs)
        .into_iter()
        .flat_map(children)
        .collect()
}

fn need_mode(item: Node<'_>) -> Mode {
    match item.child(K::RefType) {
        Some(reference) if reference.child(K::Mut).is_some() => Mode::Mut,
        Some(_) => Mode::Shr,
        None => Mode::Val,
    }
}

fn call(
    cx: &mut Context<'_>,
    expression: Node<'_>,
    bound: &Bindings,
    result: Option<String>,
) -> Result<Stmt> {
    let (call, explicit) = if expression.kind() == K::WithPerms {
        let call = children(expression)
            .into_iter()
            .find(|n| n.kind() == K::CallExpr)
            .ok_or_else(|| unsupported(expression, "a token argument without a direct call"))?;
        (
            call,
            expression.child(K::Args).map(children).unwrap_or_default(),
        )
    } else {
        (expression, vec![])
    };
    let body = cx.checked.bodies[cx.function_id().0 as usize]
        .as_ref()
        .ok_or_else(|| unsupported(call, "a token call whose body was not checked"))?;
    let target = body
        .calls
        .get(&call.index())
        .filter(|c| cx.names.token_steps.contains(&c.function.0))
        .ok_or_else(|| unsupported(call, "a call to this function from a token helper"))?;
    let callee = &cx.checked.sigs.fns[target.function.0 as usize];
    let returns_token = token(cx.checked, callee.ret);
    if !unit(cx.checked, callee.ret) && !returns_token {
        return Err(unsupported(
            call,
            "a token call that binds a pure logical result",
        ));
    }
    if result.is_some() && !returns_token {
        return Err(cx.mismatch(call));
    }
    let declared_needs = needs(
        cx.resolved
            .world
            .file(callee.file)
            .parsed
            .tree
            .node(callee.node),
    );
    if explicit.len() != declared_needs.len() {
        return Err(Box::new(
            Diagnostic::new(
                codes::PERMISSION_NOT_IN_SCOPE,
                "this call needs explicit token arguments",
                expression.span(),
                format!("expected {} token arguments", declared_needs.len()),
            )
            .help("pass the tokens after the call with a permission argument list"),
        ));
    }
    let mut logical = vec![];
    let mut tokens = vec![];
    let supply = |cx: &Context<'_>, value, mode| {
        let name = argument(cx, value, mode, bound)?;
        Ok::<_, Box<Diagnostic>>(if mode == Mode::Shr {
            LArg::Shr(name)
        } else {
            LArg::Own(name)
        })
    };
    let arguments = call.child(K::Args).map(children).unwrap_or_default();
    if arguments.len() != callee.params.len() {
        return Err(cx.mismatch(call));
    }
    for (value, p) in arguments.into_iter().zip(&callee.params) {
        if token(cx.checked, p.ty) {
            tokens.push(supply(cx, value, mode(p.mode))?);
        } else {
            logical.push(cx.expr(value)?);
        }
    }
    for (value, entry) in explicit.into_iter().zip(declared_needs) {
        tokens.push(supply(cx, value, need_mode(entry))?);
    }
    let name = cx.names.fns[&target.function].clone();
    let results = if returns_token {
        vec![result.unwrap_or_else(|| format!("$token {}", call.index()))]
    } else {
        vec![]
    };
    let operation = if callee.generics.is_empty() && callee.bounds.is_empty() {
        TokenStep::Call(name, logical, tokens, results)
    } else {
        let types = crate::lower::Types {
            sigs: &cx.checked.sigs,
            names: cx.names,
            local: Some(&body.local),
            parameters: &cx.scope().expect("the caller's signature").generics,
            never_type_used: &cx.names.never_type_used,
        };
        let ordinary = target
            .arguments
            .iter()
            .map(|ty| {
                types
                    .core_ty(*ty)
                    .ok_or_else(|| unsupported(call, "this resource call's type argument"))
            })
            .collect::<Result<_>>()?;
        TokenStep::CallInstance(
            CallTarget::Function(name, ordinary, vec![]),
            logical,
            tokens,
            results,
        )
    };
    Ok(Stmt::TokenStep(Box::new(operation)))
}

fn helper(cx: &mut Context<'_>, f: &FnSig, decl: Node<'_>) -> Result<GenericFnDecl> {
    if f.owner.is_some()
        || f.trait_owner.is_some()
        || mode(f.ret_mode) != Mode::Val
        || decl.child(K::Extern).is_some()
        || decl.child(K::Gives).is_some()
        || decl.child(K::WhereClause).is_some()
        || decl.child(K::TrustedNote).is_some()
        || f.generics.iter().any(|p| p.kind != GenericKind::Type)
    {
        return Err(unsupported(decl, "this signature of a token helper"));
    }
    let types = crate::lower::Types {
        sigs: &cx.checked.sigs,
        names: cx.names,
        local: None,
        parameters: &f.generics,
        never_type_used: &cx.names.never_type_used,
    };
    // Core binds all model types before any witnesses.
    for parameter in &f.generics {
        cx.bind_model(Receiver::Local(parameter.decl));
    }
    let mut bounds = vec![];
    for bound in &f.bounds {
        let core = types
            .application(bound)
            .ok_or_else(|| unsupported(decl, "this resource bound"))?;
        if bounds.contains(&core) {
            continue;
        }
        if cx.traits.interfaces.contains_key(&bound.interface) {
            let receiver = Receiver::from_type(cx.checked, bound.receiver, &f.generics)
                .ok_or_else(|| unsupported(decl, "this logical resource bound"))?;
            cx.bind_witness(receiver, bound.interface, decl)?;
        }
        bounds.push(core);
    }
    let entry = cx.parameters.len();
    let mut pending = vec![];
    let mut bound = Bindings::new();
    for (node, p) in decl
        .child(K::Params)
        .into_iter()
        .flat_map(children)
        .zip(&f.params)
    {
        let annotation = one(node)?;
        if token(cx.checked, p.ty) {
            let path = if annotation.kind() == K::RefType {
                one(annotation)?
            } else {
                annotation
            };
            pending.push((p.name.clone(), mode(p.mode), path));
            bound.insert(p.decl, p.name.clone());
        } else if mode(p.mode) == Mode::Val {
            let ty = cx.ty(annotation)?;
            cx.remember_model(p.decl, Some(annotation), None);
            cx.parameters.push((p.decl, ty));
        } else {
            return Err(unsupported(
                annotation,
                "a borrowed non-token parameter in a resource step",
            ));
        }
    }
    for item in needs(decl) {
        let Some(path) = path(item).filter(|p| token_path(cx.resolved, cx.file, *p)) else {
            return Err(unsupported(item, "this requirement of a token helper"));
        };
        if item.child(K::If).is_some() {
            return Err(unsupported(item, "a conditional token requirement"));
        }
        let name = if let Some(binding) = item.child(K::Ident) {
            let name = binding.text(cx.text).to_string();
            bound.insert(binding.index(), name.clone());
            name
        } else {
            format!("$token need {}", item.index())
        };
        pending.push((name, need_mode(item), path));
    }
    let needs = pending
        .into_iter()
        .map(|(name, mode, path)| {
            if mode == Mode::Mut {
                return Err(unsupported(path, "a mutable borrow of a primitive token"));
            }
            Ok(TokenParam {
                name,
                mode,
                ty: token_type(cx, path)?,
            })
        })
        .collect::<Result<_>>()?;
    let domains = cx.parameters[entry..]
        .iter()
        .map(|(_, ty)| ty.clone())
        .collect();
    let mut results = vec![];
    let mut gives = vec![];
    if !unit(cx.checked, f.ret) {
        let result = one(decl
            .child(K::Ret)
            .ok_or_else(|| unsupported(decl, "a missing result type"))?)?;
        if token(cx.checked, f.ret) {
            gives.push(token_type(cx, result)?);
        } else {
            results.push(cx.ty(result)?);
        }
    }
    let body = decl
        .child(K::Block)
        .ok_or_else(|| unsupported(decl, "a token helper without a checked body"))?;
    let pieces = children(body);
    let (statements, tail) = match pieces.split_last() {
        Some((statement, prefix)) if let Some(ret) = statement.child(K::ReturnExpr) => {
            let value = children(ret).into_iter().next();
            (prefix, value)
        }
        Some((tail, prefix)) if tail.kind() == K::ExprStmt && tail.child(K::Semi).is_none() => {
            (prefix, Some(one(*tail)?))
        }
        _ => (pieces.as_slice(), None),
    };
    let mut steps = vec![];
    for statement in statements {
        if statement.kind() == K::ExprStmt {
            steps.push(call(cx, one(*statement)?, &bound, None)?);
        } else if statement.kind() == K::LetStmt {
            let parts = children(*statement);
            let [pattern, initializer] = parts.as_slice() else {
                return Err(unsupported(
                    *statement,
                    "a token binding with a type annotation",
                ));
            };
            let name = crate::pattern_binding(cx.resolved, cx.file, *pattern)
                .ok_or_else(|| unsupported(*pattern, "this token binding pattern"))?;
            let result = format!("$token local {}", name.index());
            steps.push(call(cx, *initializer, &bound, Some(result.clone()))?);
            bound.insert(name.index(), result);
        } else {
            return Err(unsupported(*statement, "this statement in a token helper"));
        }
    }
    if !gives.is_empty() {
        let value = tail.ok_or_else(|| unsupported(body, "a token result without a value"))?;
        let name = if matches!(value.kind(), K::CallExpr | K::WithPerms) {
            let name = format!("$token result {}", value.index());
            steps.push(call(cx, value, &bound, Some(name.clone()))?);
            name
        } else {
            argument(cx, value, Mode::Val, &bound)?
        };
        steps.push(Stmt::TokenStep(Box::new(TokenStep::Return(
            vec![],
            vec![name],
        ))));
    } else if let [result] = results.as_slice() {
        let value = tail.ok_or_else(|| unsupported(body, "a logical result without a value"))?;
        let term = cx.logical_value(value, result, value)?;
        steps.push(Stmt::TokenStep(Box::new(TokenStep::Return(
            vec![term],
            vec![],
        ))));
    } else {
        if let Some(value) = tail
            && (value.kind() != K::TupleExpr || !children(value).is_empty())
        {
            steps.push(call(cx, value, &bound, None)?);
        }
        steps.push(Stmt::Ret(Operand::Unit, vec![]));
    }
    Ok(GenericFnDecl {
        parameters: crate::generic_parameters(&f.generics),
        bounds,
        equalities: vec![],
        logical: false,
        definition: FnDecl {
            name: cx.names.fns[&cx.function_id()].clone(),
            trusted: None,
            intrinsic: None,
            resource_step: true,
            token_contract: Some(TokenContract {
                domains,
                needs,
                results,
                gives,
            }),
            linkage: Linkage::Internal,
            params: vec![],
            lparams: vec![],
            needs: vec![],
            needs_p: vec![],
            ret: Ty::Unit,
            gives: vec![],
            gives_p: vec![],
            typed_postcondition: None,
            body: Some(Stmt::Block(steps)),
            lresults: vec![],
            ret_mode: Mode::Val,
        },
    })
}

pub(super) fn elaborate(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    traits: &Traits,
    mut environment: CheckedLogicEnv,
    program: &mut Program,
    diags: &mut Vec<(FileId, Diagnostic)>,
) {
    let ordinary = program.fns.len();
    let generic = program.generics.functions.len();
    let start = diags.len();
    for id in names.token_steps.iter().copied().map(FnId) {
        let f = &checked.sigs.fns[id.0 as usize];
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        let mut cx = Context::new(resolved, checked, names, traits, id, None, environment);
        let lowered = helper(&mut cx, f, decl);
        environment = cx.environment;
        match lowered {
            Ok(f) if f.parameters.is_empty() && f.bounds.is_empty() => {
                program.fns.push(f.definition)
            }
            Ok(f) => program.generics.functions.push(f),
            Err(error) => diags.push((f.file, *error)),
        }
    }
    if diags.len() == start
        && let Err(error) = proverb_core::check_token_helpers(&mut environment, program)
    {
        let id = names
            .token_steps
            .iter()
            .copied()
            .map(FnId)
            .find(|id| {
                error
                    .split_once(": ")
                    .is_some_and(|(name, _)| name == names.fns[id])
            })
            .unwrap_or_else(|| FnId(*names.token_steps.first().unwrap()));
        let f = &checked.sigs.fns[id.0 as usize];
        let (headline, hint) = if error.contains("cyclic erased resource steps") {
            (
                "a token helper cannot call itself recursively",
                "remove the cycle between the resource helpers",
            )
        } else if error.contains("a borrowed token") {
            (
                "this helper consumes a token it only borrowed",
                "borrow the token at the call or require an owned input",
            )
        } else if error.contains("live token") {
            (
                "this helper uses a token after transferring it",
                "borrow the token if the later use still needs it",
            )
        } else {
            (
                "this helper cannot satisfy its token contract",
                "check the argument types, token locations and contribution indices",
            )
        };
        diags.push((
            f.file,
            Diagnostic::new(
                proverb_types::codes::MISMATCH,
                headline,
                f.name_span,
                "in this resource helper",
            )
            .help(hint),
        ));
    }
    if diags.len() != start {
        program.fns.truncate(ordinary);
        program.generics.functions.truncate(generic);
    }
}
