//! Typed source resource helpers share Core's model and witness telescope.

use super::*;
use proverb_core::generics::{calls::member_scope, environment::Scope};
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
    if !f.resource_step {
        return false;
    }
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    token(checked, f.ret)
        || f.params.iter().any(|p| token(checked, p.ty))
        || needs(decl)
            .into_iter()
            .filter_map(path)
            .any(|p| token_path(resolved, f.file, p))
        || decl
            .child(K::Ret)
            .and_then(|ret| ret.child(K::NamedRet))
            .into_iter()
            .flat_map(children)
            .filter_map(path)
            .any(|p| token_path(resolved, f.file, p))
}

fn is_create(resolved: &Resolved, checked: &Checked, f: &FnSig) -> bool {
    if f.name != "create"
        || !f.resource_step
        || f.receiver.is_some()
        || resolved.world.std_module("perm") != Some(resolved.world.file(f.file).module)
    {
        return false;
    }
    let Some(owner) = f.owner.map(|id| &checked.sigs.impls[id.0 as usize]) else {
        return false;
    };
    if owner.interface.is_some() || !token(checked, owner.self_ty) {
        return false;
    }
    let [value, validity] = f.params.as_slice() else {
        return false;
    };
    if mode(value.mode) != Mode::Val
        || mode(validity.mode) != Mode::Val
        || checked.sigs.interner.global_kind(value.ty) != Kind::Param(0)
        || validity.proof_type.is_none()
    {
        return false;
    }
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    decl.child(K::TrustedNote).is_some()
        && [K::Block, K::Extern, K::Needs, K::Gives, K::WhereClause]
            .into_iter()
            .all(|kind| decl.child(kind).is_none())
}

/// Pure logical bodies are checked without the ordinary body call table.
pub(super) fn create_path(cx: &Context<'_>, segments: &[Node<'_>]) -> bool {
    let [.., receiver, member] = segments else {
        return false;
    };
    let (Some(receiver), Some(member)) = (receiver.child(K::Ident), member.child(K::Ident)) else {
        return false;
    };
    member.text(cx.text) == "create"
        && resolved_at(cx.resolved, cx.file, member.index()) == Some(Def::Member)
        && matches!(resolved_at(cx.resolved, cx.file, receiver.index()), Some(Def::Item(id))
            if cx.resolved.world.is_std_item(id, "perm", "Token"))
        && cx.checked.sigs.fns.iter().any(|f| {
            is_create(cx.resolved, cx.checked, f)
                && cx
                    .resolved
                    .world
                    .visibility_permits(f.vis, f.visibility_file, cx.file)
        })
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Output {
    Logical,
    Token,
}

enum Destination<'a> {
    Discard,
    Bind(Node<'a>),
    Return(&'a [Output]),
}

struct ResourceCall {
    statement: Stmt,
    logical: Vec<Term>,
    tokens: Vec<String>,
}

struct BoundOutputs {
    names: Vec<String>,
    logical: Vec<Term>,
    tokens: Vec<String>,
}

fn bind_outputs(
    cx: &mut Context<'_>,
    call: Node<'_>,
    bound: &mut Bindings,
    destination: Destination<'_>,
    shapes: &[Output],
    domains: Vec<Term>,
) -> Result<BoundOutputs> {
    let output_bindings = match destination {
        Destination::Discard if shapes.contains(&Output::Logical) => {
            return Err(unsupported(call, "a discarded logical resource result"));
        }
        Destination::Bind(pattern) => {
            let patterns = if pattern.kind() == K::TuplePat {
                children(pattern)
            } else {
                vec![pattern]
            };
            if patterns.len() != shapes.len() {
                return Err(cx.mismatch(pattern));
            }
            patterns
                .into_iter()
                .map(|pattern| {
                    crate::pattern_binding(cx.resolved, cx.file, pattern)
                        .map(|name| Some(name.index()))
                        .ok_or_else(|| unsupported(pattern, "this resource result binding"))
                })
                .collect::<Result<Vec<_>>>()?
        }
        Destination::Return(expected) if expected != shapes => {
            return Err(cx.mismatch(call));
        }
        _ => vec![None; shapes.len()],
    };
    let logical_count = domains.len();
    let mut domains = domains.into_iter();
    let mut logical_names = Vec::with_capacity(logical_count);
    let mut token_names = Vec::with_capacity(shapes.len() - logical_count);
    for (position, (kind, binding)) in shapes.iter().zip(output_bindings).enumerate() {
        let name = format!("$resource result {} {position}", call.index());
        match kind {
            Output::Logical => {
                cx.parameters
                    .push((binding.unwrap_or(u32::MAX), domains.next().unwrap()));
                logical_names.push(name);
            }
            Output::Token => {
                if let Some(binding) = binding {
                    bound.insert(binding, name.clone());
                }
                token_names.push(name);
            }
        }
    }
    let (logical_results, token_results) = if matches!(destination, Destination::Return(_)) {
        let logical_results = (0..logical_count)
            .rev()
            .map(|i| Term::Bound { index: i as u32 })
            .collect();
        (logical_results, token_names.clone())
    } else {
        (vec![], vec![])
    };
    logical_names.extend(token_names);
    Ok(BoundOutputs {
        names: logical_names,
        logical: logical_results,
        tokens: token_results,
    })
}

struct Calls<'a> {
    program: &'a Program,
    headers: &'a BTreeMap<u32, Header>,
    scope: Scope,
    witness_depth: usize,
}

fn create(
    calls: &Calls<'_>,
    cx: &mut Context<'_>,
    call: Node<'_>,
    body: &proverb_types::Body,
    target: &proverb_types::BodyCall,
    bound: &mut Bindings,
    destination: Destination<'_>,
) -> Result<ResourceCall> {
    let arguments = call.child(K::Args).map(children).unwrap_or_default();
    let [value, proof] = arguments.as_slice() else {
        return Err(cx.mismatch(call));
    };
    let [resource, ..] = target.arguments.as_slice() else {
        return Err(unsupported(
            call,
            "a token creation without a selected resource type",
        ));
    };
    let types = crate::lower::Types {
        sigs: &cx.checked.sigs,
        names: cx.names,
        local: Some(&body.local),
        parameters: &cx.scope().expect("the caller's signature").generics,
        never_type_used: &cx.names.never_type_used,
    };
    let carrier = types
        .core_ty(*resource)
        .ok_or_else(|| unsupported(*value, "this token carrier"))?;
    let value = cx.expr(*value)?;
    let locals = cx.parameters[calls.witness_depth..]
        .iter()
        .map(|(_, domain)| domain.clone())
        .collect::<Vec<_>>();
    let (_, required, domain) = proverb_core::logical_witness::create_result_types(
        calls.program,
        &calls.scope,
        &locals,
        &carrier,
        &value,
    )
    .map_err(|_| cx.mismatch(call))?;
    let validity = cx.logical_value(*proof, &required, *proof)?;
    let result = bind_outputs(
        cx,
        call,
        bound,
        destination,
        &[Output::Logical, Output::Token],
        vec![domain],
    )?;
    let [location, token] = result
        .names
        .try_into()
        .expect("Create binds a location and token");
    Ok(ResourceCall {
        statement: Stmt::TokenStep(Box::new(TokenStep::Create(
            carrier, value, validity, location, token,
        ))),
        logical: result.logical,
        tokens: result.tokens,
    })
}

fn call(
    calls: &Calls<'_>,
    cx: &mut Context<'_>,
    expression: Node<'_>,
    bound: &mut Bindings,
    destination: Destination<'_>,
) -> Result<ResourceCall> {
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
        .ok_or_else(|| unsupported(call, "a call to this function from a token helper"))?;
    let callee = &cx.checked.sigs.fns[target.function.0 as usize];
    if is_create(cx.resolved, cx.checked, callee) {
        if !explicit.is_empty() {
            return Err(cx.mismatch(expression));
        }
        return create(calls, cx, call, body, target, bound, destination);
    }
    let header = calls
        .headers
        .get(&target.function.0)
        .ok_or_else(|| unsupported(call, "a call to this function from a token helper"))?;
    let declaration = &header.declaration;
    let signature = declaration.definition.token_contract.as_ref().unwrap();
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
    let name = declaration.definition.name.clone();
    let generic = !declaration.parameters.is_empty() || !declaration.bounds.is_empty();
    let ordinary = if generic {
        let types = crate::lower::Types {
            sigs: &cx.checked.sigs,
            names: cx.names,
            local: Some(&body.local),
            parameters: &cx.scope().expect("the caller's signature").generics,
            never_type_used: &cx.names.never_type_used,
        };
        target
            .arguments
            .iter()
            .map(|ty| {
                types
                    .core_ty(*ty)
                    .ok_or_else(|| unsupported(call, "this resource call's type argument"))
            })
            .collect::<Result<Vec<_>>>()?
    } else {
        vec![]
    };
    let domains = if signature.results.is_empty() {
        vec![]
    } else {
        proverb_core::token_call_result_domains(
            calls.program,
            &calls.scope,
            declaration,
            &ordinary,
            &logical,
            cx.parameters.len() - calls.witness_depth,
        )
        .map_err(|_| cx.mismatch(call))?
    };
    let BoundOutputs {
        names: results,
        logical: logical_results,
        tokens: token_results,
    } = bind_outputs(cx, call, bound, destination, &header.outputs, domains)?;
    let operation = if generic {
        TokenStep::CallInstance(
            CallTarget::Function(name, ordinary, vec![]),
            logical,
            tokens,
            results,
        )
    } else {
        TokenStep::Call(name, logical, tokens, results)
    };
    Ok(ResourceCall {
        statement: Stmt::TokenStep(Box::new(operation)),
        logical: logical_results,
        tokens: token_results,
    })
}

struct Header {
    declaration: GenericFnDecl,
    outputs: Vec<Output>,
    tokens: Bindings,
    parameters: Vec<(u32, Term)>,
    witness_parameters: Vec<(Receiver, proverb_resolve::ItemId, usize)>,
    runtime_models: Vec<(Receiver, usize)>,
    model_values: BTreeMap<u32, Receiver>,
    witness_depth: usize,
}

fn header(cx: &mut Context<'_>, f: &FnSig, decl: Node<'_>) -> Result<Header> {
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
    let mut outputs = vec![];
    if !unit(cx.checked, f.ret) {
        let result = one(decl
            .child(K::Ret)
            .ok_or_else(|| unsupported(decl, "a missing result type"))?)?;
        let parameters = if result.kind() == K::NamedRet {
            children(result)
                .into_iter()
                .map(|entry| Ok((one(entry)?, entry.child(K::Ident))))
                .collect::<Result<Vec<_>>>()?
        } else {
            vec![(result, None)]
        };
        let depth = cx.parameters.len();
        for (ty, binding) in parameters {
            if token_path(cx.resolved, cx.file, ty) || token(cx.checked, f.ret) {
                outputs.push(Output::Token);
                gives.push(token_type(cx, ty)?);
            } else {
                outputs.push(Output::Logical);
                let domain = cx.ty(ty)?;
                if let Some(binding) = binding {
                    cx.remember_model(binding.index(), Some(ty), None);
                    cx.parameters.push((binding.index(), domain.clone()));
                }
                results.push(domain);
            }
        }
        // Core's token outputs are scoped over the full logical result
        // telescope, even when their source positions occur earlier.
        let mut remaining = results.len();
        let mut tokens = gives.iter_mut();
        for output in &outputs {
            match output {
                Output::Logical => remaining -= 1,
                Output::Token => {
                    let token = tokens.next().unwrap();
                    if remaining != 0 {
                        token.location = traits::shifted(&token.location, remaining as u32, 0);
                        token.contribution =
                            traits::shifted(&token.contribution, remaining as u32, 0);
                    }
                }
            }
        }
        cx.parameters.truncate(depth);
    }
    let declaration = GenericFnDecl {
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
            body: None,
            lresults: vec![],
            ret_mode: Mode::Val,
        },
    };
    Ok(Header {
        declaration,
        outputs,
        tokens: bound,
        parameters: std::mem::take(&mut cx.parameters),
        witness_parameters: std::mem::take(&mut cx.witness_parameters),
        runtime_models: std::mem::take(&mut cx.runtime_models),
        model_values: std::mem::take(&mut cx.model_values),
        witness_depth: entry,
    })
}

fn body(
    cx: &mut Context<'_>,
    decl: Node<'_>,
    calls: &Calls<'_>,
    header: &Header,
    mut bound: Bindings,
) -> Result<Stmt> {
    let entry = cx.parameters.len();
    let TokenContract { results, gives, .. } = header
        .declaration
        .definition
        .token_contract
        .as_ref()
        .unwrap();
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
            steps.push(
                call(
                    calls,
                    cx,
                    one(*statement)?,
                    &mut bound,
                    Destination::Discard,
                )?
                .statement,
            );
        } else if statement.kind() == K::LetStmt {
            let parts = children(*statement);
            let [pattern, initializer] = parts.as_slice() else {
                return Err(unsupported(
                    *statement,
                    "a token binding with a type annotation",
                ));
            };
            steps.push(
                call(
                    calls,
                    cx,
                    *initializer,
                    &mut bound,
                    Destination::Bind(*pattern),
                )?
                .statement,
            );
        } else {
            return Err(unsupported(*statement, "this statement in a token helper"));
        }
    }
    if header.outputs.is_empty() {
        if let Some(value) = tail
            && (value.kind() != K::TupleExpr || !children(value).is_empty())
        {
            steps.push(call(calls, cx, value, &mut bound, Destination::Discard)?.statement);
        }
        steps.push(Stmt::Ret(Operand::Unit, vec![]));
        return Ok(Stmt::Block(steps));
    }
    let mut value = tail.ok_or_else(|| unsupported(body, "a resource result without a value"))?;
    while value.kind() == K::ParenExpr {
        value = one(value)?;
    }
    let plain_call = if value.kind() == K::WithPerms {
        children(value)
            .into_iter()
            .find(|n| n.kind() == K::CallExpr)
    } else {
        Some(value)
    };
    let resource_call = plain_call
        .and_then(|call| {
            cx.checked.bodies[cx.function_id().0 as usize]
                .as_ref()?
                .calls
                .get(&call.index())
        })
        .is_some_and(|call| {
            calls.headers.contains_key(&call.function.0)
                || is_create(
                    cx.resolved,
                    cx.checked,
                    &cx.checked.sigs.fns[call.function.0 as usize],
                )
        });
    let (logical, tokens) = if resource_call {
        let output = call(
            calls,
            cx,
            value,
            &mut bound,
            Destination::Return(&header.outputs),
        )?;
        steps.push(output.statement);
        (output.logical, output.tokens)
    } else {
        let values = if header.outputs.len() == 1 {
            vec![value]
        } else if value.kind() == K::TupleExpr {
            children(value)
        } else {
            return Err(unsupported(value, "this resource result expression"));
        };
        if values.len() != header.outputs.len() {
            return Err(cx.mismatch(value));
        }
        let mut images = (0..entry)
            .rev()
            .map(|index| Term::Bound {
                index: (index + cx.parameters.len() - entry) as u32,
            })
            .collect::<Vec<_>>();
        let mut logical = Vec::with_capacity(results.len());
        let mut tokens = Vec::with_capacity(gives.len());
        for (value, kind) in values.into_iter().zip(&header.outputs) {
            match kind {
                Output::Logical => {
                    let result = &results[logical.len()];
                    let domain =
                        proverb_core::typed_postcondition::join::substitute(&images, result)
                            .map_err(|_| cx.mismatch(value))?;
                    let term = cx.logical_value(value, &domain, value)?;
                    images.push(term.clone());
                    logical.push(term);
                }
                Output::Token => tokens.push(argument(cx, value, Mode::Val, &bound)?),
            }
        }
        (logical, tokens)
    };
    steps.push(Stmt::TokenStep(Box::new(TokenStep::Return(
        logical, tokens,
    ))));
    Ok(Stmt::Block(steps))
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
    let mut headers = BTreeMap::new();
    for id in names.token_steps.iter().copied().map(FnId) {
        let f = &checked.sigs.fns[id.0 as usize];
        if is_create(resolved, checked, f) {
            continue;
        }
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        let mut cx = Context::new(resolved, checked, names, traits, id, None, environment);
        let result = header(&mut cx, f, decl);
        environment = cx.environment;
        match result {
            Ok(header) => {
                headers.insert(id.0, header);
            }
            Err(error) => diags.push((f.file, *error)),
        }
    }
    if diags.len() != start {
        return;
    }
    let mut bodies = Vec::with_capacity(headers.len());
    for id in names.token_steps.iter().copied() {
        let Some(header) = headers.get_mut(&id) else {
            continue;
        };
        let f = &checked.sigs.fns[id as usize];
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        let mut cx = Context::new(
            resolved,
            checked,
            names,
            traits,
            FnId(id),
            None,
            environment,
        );
        cx.parameters = std::mem::take(&mut header.parameters);
        cx.witness_parameters = std::mem::take(&mut header.witness_parameters);
        cx.runtime_models = std::mem::take(&mut header.runtime_models);
        cx.model_values = std::mem::take(&mut header.model_values);
        let tokens = std::mem::take(&mut header.tokens);
        let header = &headers[&id];
        let calls = Calls {
            program,
            headers: &headers,
            scope: member_scope(&Scope::default(), &header.declaration),
            witness_depth: header.witness_depth,
        };
        let result = body(&mut cx, decl, &calls, header, tokens);
        environment = cx.environment;
        match result {
            Ok(body) => bodies.push((id, body)),
            Err(error) => diags.push((f.file, *error)),
        }
    }
    if diags.len() != start {
        return;
    }
    for (id, body) in bodies {
        let mut f = headers.remove(&id).unwrap().declaration;
        f.definition.body = Some(body);
        if f.parameters.is_empty() && f.bounds.is_empty() {
            program.fns.push(f.definition);
        } else {
            program.generics.functions.push(f);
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
