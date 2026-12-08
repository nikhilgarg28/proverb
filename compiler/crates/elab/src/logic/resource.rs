//! Typed source resource helpers share Core's model and witness telescope.

use super::*;
use crate::lower::{ResourceSite, RuntimeTokenSite};
mod primitives;
mod record;
mod record_contract;
mod runtime_body;
use primitives::Primitive;
use proverb_core::generics::{calls::member_scope, environment::Scope, substitute::Substitution};
use proverb_core::{
    Arg, CallTarget, FnDecl, GenericFnDecl, LArg, Linkage, Mode, Operand, Place, Program, Stmt,
    TokenCallInputs, TokenCallResults, TokenContract, TokenInput, TokenParam, TokenProof,
    TokenStep, TokenType, Ty,
};
use proverb_types::{FnSig, GenericKind, Kind, Std};
pub(super) use record::Schema as RecordSchema;
pub(crate) use record::{end as end_record, item as record_item};
pub(super) use runtime_body::mask_resource_markers;
use std::rc::Rc;

#[derive(Default)]
pub(super) struct ProofBridges {
    inputs: BTreeSet<u32>,
    outputs: BTreeSet<u32>,
    loop_snapshots: BTreeSet<u32>,
}

impl ProofBridges {
    pub(super) fn is_empty(&self) -> bool {
        self.inputs.is_empty() && self.outputs.is_empty() && self.loop_snapshots.is_empty()
    }

    pub(super) fn attach_input_sites(
        &self,
        body: &Stmt,
        sites: Option<&crate::lower::ProofSites>,
        parameter_prefix: usize,
    ) -> Option<crate::lower::ProofSites> {
        if self.inputs.is_empty() && parameter_prefix == 0 {
            return None;
        }
        let mut sites = sites?.clone();
        if parameter_prefix != 0 {
            // The parameter ledger is outside the original source block.
            for (boundary, _) in &mut sites.events {
                boundary.path.insert(0, parameter_prefix);
            }
            sites.match_names = std::mem::take(&mut sites.match_names)
                .into_iter()
                .map(|(mut path, names)| {
                    path.insert(0, parameter_prefix);
                    (path, names)
                })
                .collect();
            // Trace points visit the ledger preamble and then the enclosed block.
            for (range, _) in &mut sites.origins {
                range.start += parameter_prefix + 1;
                range.end += parameter_prefix + 1;
            }
        }
        if !self.inputs.is_empty() {
            runtime_body::attach_input_sites(body, &mut sites);
        }
        Some(sites)
    }
}

pub(super) fn requested_proofs(
    cx: &Context<'_>,
    sites: &[ResourceSite],
    proofs: Option<&crate::lower::ProofSites>,
) -> ProofBridges {
    use crate::lower::ProofEvent;
    let Some(proofs) = proofs else {
        return ProofBridges::default();
    };
    let tree = &cx.resolved.world.file(cx.file).parsed.tree;
    let body = cx.checked.bodies[cx.function_id().0 as usize]
        .as_ref()
        .unwrap();
    let bindings: BTreeSet<_> = proofs
        .events
        .iter()
        .filter_map(|(_, event)| {
            let node = match event {
                ProofEvent::Statement(node)
                | ProofEvent::Export {
                    statement: node, ..
                } => *node,
                _ => return None,
            };
            tree.node(node)
                .child(K::IdentPat)?
                .child(K::Ident)
                .map(|name| name.index())
        })
        .collect();
    let mut inputs = BTreeSet::new();
    if !bindings.is_empty() {
        for site in sites {
            let statement = tree.node(site.source);
            let Some((call, target)) = direct_call(statement)
                .and_then(|call| Some((call, body.calls.get(&call.index())?.function)))
            else {
                continue;
            };
            if !cx.names.token_steps.contains(&target.0) {
                continue;
            }
            let signature = &cx.checked.sigs.fns[target.0 as usize];
            let primitive = Primitive::of(cx.resolved, cx.checked, signature);
            for (position, source) in call
                .child(K::Args)
                .map(children)
                .unwrap_or_default()
                .into_iter()
                .skip(usize::from(
                    signature.receiver.is_some() && call.kind() != K::MethodCall,
                ))
                .enumerate()
            {
                let proof = match primitive {
                    Some(Primitive::Create) => position == 1,
                    Some(Primitive::Update | Primitive::ValidateTwo) => position == 2,
                    Some(_) => false,
                    None => signature
                        .params
                        .get(position)
                        .is_some_and(|p| p.proof_type.is_some()),
                };
                if proof {
                    let mut path = source;
                    while path.kind() == K::ParenExpr {
                        let Ok(inner) = one(path) else { break };
                        path = inner;
                    }
                    let name = path.child(K::PathSeg).and_then(|path| path.child(K::Ident));
                    if let Some(Def::Local(local)) =
                        name.and_then(|name| resolved_at(cx.resolved, cx.file, name.index()))
                        && bindings.contains(&local.decl)
                    {
                        inputs.insert(source.index());
                    }
                }
            }
        }
    }
    // Loop cutpoints abstract the current integer model. Retain the
    // range at an explicitly written read even if the primitive takes a
    // proof term entirely within the ledger.
    let loop_snapshots = if proofs
        .events
        .iter()
        .any(|(_, event)| matches!(event, ProofEvent::LoopEntry { .. }))
    {
        sites
            .iter()
            .filter_map(|site| site.snapshot_binding)
            .filter(|binding| bindings.contains(binding))
            .collect()
    } else {
        BTreeSet::new()
    };
    ProofBridges {
        inputs,
        outputs: requested_exports(cx, sites, proofs),
        loop_snapshots,
    }
}

pub(super) fn requested_exports(
    cx: &Context<'_>,
    sites: &[ResourceSite],
    proofs: &crate::lower::ProofSites,
) -> BTreeSet<u32> {
    use crate::lower::ProofEvent;
    let file = cx.file;
    let tree = &cx.resolved.world.file(file).parsed.tree;
    let uses = &cx.resolved.files[file.0 as usize].uses;
    let body = cx.checked.bodies[cx.function_id().0 as usize]
        .as_ref()
        .unwrap();
    let mut candidates = BTreeSet::new();
    for site in sites {
        let statement = tree.node(site.source);
        if statement.kind() != K::LetStmt {
            continue;
        }
        let Some(call) = direct_call(statement).and_then(|call| body.calls.get(&call.index()))
        else {
            continue;
        };
        let target = call.function.0;
        if !cx.names.token_steps.contains(&target) {
            continue;
        }
        let signature = &cx.checked.sigs.fns[target as usize];
        if matches!(
            Primitive::of(cx.resolved, cx.checked, signature),
            Some(primitive) if !matches!(primitive, Primitive::Validate | Primitive::ValidateTwo)
        ) {
            continue;
        }
        let mut add = |pattern| {
            if let Some(name) = crate::pattern_binding(cx.resolved, file, pattern) {
                candidates.insert(name.index());
            }
        };
        if let Some(pattern) = statement
            .child(K::IdentPat)
            .or_else(|| statement.child(K::TuplePat))
        {
            if pattern.kind() == K::TuplePat {
                for part in children(pattern) {
                    add(part);
                }
            } else {
                add(pattern);
            }
        }
        if let Some(bindings) = statement.child(K::PermBinds) {
            for part in children(bindings) {
                if part.kind() == K::NamedPerms {
                    for entry in children(part) {
                        if let Some(name) = entry.children().filter(|n| n.kind() == K::Ident).nth(1)
                        {
                            candidates.insert(name.index());
                        }
                    }
                }
            }
            candidates.extend(
                bindings
                    .children()
                    .filter(|part| part.kind() == K::Ident)
                    .map(|name| name.index()),
            );
        }
    }
    let mut exports = BTreeSet::new();
    if candidates.is_empty() {
        return exports;
    }
    for (_, event) in &proofs.events {
        let node = match event {
            ProofEvent::Statement(node) | ProofEvent::CaptureArgument(node) => *node,
            ProofEvent::Export { value, .. } => *value,
            _ => continue,
        };
        let end = tree.node(node).end_index();
        let start = uses.partition_point(|usage| usage.at < node);
        for usage in uses[start..].iter().take_while(|usage| usage.at < end) {
            if let Def::Local(local) = usage.def
                && candidates.contains(&local.decl)
            {
                exports.insert(local.decl);
            }
        }
    }
    exports
}

pub(super) struct PreparedCertificate {
    pub token_contract: Option<TokenContract>,
    pub parameter_prefix: usize,
}

pub(super) fn lower_for_certificate<'source>(
    mut cx: Context<'source>,
    program: &mut Program,
    scope: Scope,
    sites: &[ResourceSite],
    body: &mut Stmt,
    bridges: &ProofBridges,
) -> (Context<'source>, Result<PreparedCertificate>) {
    let tree = &cx.resolved.world.file(cx.file).parsed.tree;
    let signature = &cx.checked.sigs.fns[cx.function_id().0 as usize];
    let checked_body = cx.checked.bodies[cx.function_id().0 as usize]
        .as_ref()
        .unwrap();
    let mut helpers: BTreeSet<_> = checked_body
        .calls
        .values()
        .map(|call| call.function.0)
        .filter(|id| cx.names.token_steps.contains(id))
        .filter(|id| {
            Primitive::of(cx.resolved, cx.checked, &cx.checked.sigs.fns[*id as usize]).is_none()
        })
        .map(|id| call_signature(cx.resolved, cx.checked, FnId(id)).0)
        .collect();
    let id = cx.function_id().0;
    if cx.names.token_steps.contains(&id) {
        helpers.insert(id);
    }
    let schemas = if helpers.iter().any(|&id| {
        let signature = &cx.checked.sigs.fns[id as usize];
        !signature.record_needs.is_empty() || !signature.record_gives.is_empty()
    }) {
        record::Schemas::for_bodies(false)
    } else {
        record::Schemas::default()
    };
    let mut headers = BTreeMap::new();
    for id in helpers {
        let signature = &cx.checked.sigs.fns[id as usize];
        let declaration = cx
            .resolved
            .world
            .file(signature.file)
            .parsed
            .tree
            .node(signature.node);
        let mut helper = Context::new(
            cx.resolved,
            cx.checked,
            cx.names,
            cx.traits,
            FnId(id),
            None,
            cx.environment,
        );
        let result = header(&mut helper, &schemas, signature, declaration);
        cx.environment = helper.environment;
        match result {
            Ok(header) => {
                headers.insert(id, header);
            }
            Err(error) => return (cx, Err(error)),
        }
    }
    let result = (|| {
        bind_runtime_witnesses(
            &mut cx,
            program,
            &scope,
            signature,
            tree.node(signature.node),
        )?;
        let calls = Calls {
            program,
            headers: &headers,
            schemas: &schemas,
            scope,
            witness_depth: cx.parameters.len(),
            track_token_types: true,
        };
        let entry = headers.get(&id);
        let parameter_prefix =
            runtime_body::lower(&mut cx, &calls, tree, sites, body, bridges, entry)?;
        Ok(PreparedCertificate {
            token_contract: entry
                .and_then(|entry| entry.declaration.definition.token_contract.clone()),
            parameter_prefix,
        })
    })();
    if result.is_ok() {
        schemas.attach_layouts(program, cx.names);
    }
    (cx, result)
}

pub(crate) fn token_path(resolved: &Resolved, file: FileId, path: Node<'_>) -> bool {
    path.kind() == K::PathType
        && path.children().filter(|n| n.kind() == K::PathSeg).last()
            .and_then(|s| s.child(K::Ident))
            .and_then(|name| resolved_at(resolved, file, name.index()))
            .is_some_and(|def| matches!(def, Def::Item(id) if resolved.world.is_std_item(id, "perm", "Token")))
}

pub(crate) fn token(checked: &Checked, ty: proverb_types::Ty) -> bool {
    matches!(
        checked.sigs.interner.global_kind(ty),
        Kind::Std(Std::Token, _)
    )
}

fn path(item: Node<'_>) -> Option<Node<'_>> {
    item.child(K::PathType)
        .or_else(|| item.child(K::RefType)?.child(K::PathType))
}

pub(super) fn token_need(resolved: &Resolved, file: FileId, item: Node<'_>) -> bool {
    path(item).is_some_and(|path| token_path(resolved, file, path))
}

pub(crate) fn ledger_generic(parameter: &proverb_types::Generic) -> bool {
    parameter.kind == GenericKind::Logical && parameter.opaque_index.is_none()
}

pub(crate) fn contract_ledger_generic(
    f: &FnSig,
    parameter: &proverb_types::Generic,
    has_index_requirement: bool,
) -> bool {
    parameter.kind == GenericKind::Logical
        && (parameter.opaque_index.is_none()
            || !f.record_needs.is_empty()
            || !f.record_gives.is_empty()
            || has_index_requirement)
}

pub(crate) fn has_index_requirement(resolved: &Resolved, f: &FnSig, declaration: Node<'_>) -> bool {
    f.generics
        .iter()
        .any(|parameter| parameter.opaque_index.is_some())
        && !ledger_proof_requirements(resolved, f, declaration).is_empty()
}

/// Keep proofs that mention an erased index or permission field in the
/// telescope that carries the actual checked logical value.
pub(super) fn ledger_proof_requirements(
    resolved: &Resolved,
    signature: &FnSig,
    declaration: Node<'_>,
) -> BTreeSet<u32> {
    let mut proofs = BTreeSet::new();
    if signature.resource_step {
        return proofs;
    }
    let tree = &resolved.world.file(signature.file).parsed.tree;
    let mut logical_bindings: BTreeSet<_> = signature
        .record_needs
        .iter()
        .filter_map(|need| Some(tree.node(need.node).child(K::Ident)?.index()))
        .chain(
            signature
                .generics
                .iter()
                .filter_map(|parameter| parameter.opaque_index.map(|_| parameter.decl)),
        )
        .collect();
    if logical_bindings.is_empty() {
        return proofs;
    }
    let uses = &resolved.files[signature.file.0 as usize].uses;
    for entry in needs(declaration) {
        let Some(proof) = entry.child(K::ProofType) else {
            continue;
        };
        let start = uses.partition_point(|site| site.at < proof.index());
        if uses[start..]
            .iter()
            .take_while(|site| site.at < proof.end_index())
            .any(|site| matches!(site.def, Def::Local(local) if logical_bindings.contains(&local.decl)))
        {
            proofs.insert(entry.index());
            if let Some(binding) = entry.child(K::Ident) {
                logical_bindings.insert(binding.index());
            }
        }
    }
    proofs
}

pub(crate) fn trait_arguments(path: Node<'_>) -> Vec<Node<'_>> {
    path.children()
        .filter(|part| part.kind() == K::PathSeg)
        .last()
        .and_then(|segment| segment.child(K::GenericArgs))
        .map(children)
        .unwrap_or_default()
}

pub(crate) fn has_token_signature(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    f: &FnSig,
) -> bool {
    if f.logic && !f.resource_step {
        return false;
    }
    if !f.record_needs.is_empty() || !f.record_gives.is_empty() {
        return true;
    }
    if token(checked, f.ret) || f.params.iter().any(|p| token(checked, p.ty)) {
        return true;
    }
    if !names.token_records.is_empty()
        && (record_item(checked, names, f.ret).is_some()
            || f.params
                .iter()
                .any(|p| record_item(checked, names, p.ty).is_some()))
    {
        return true;
    }
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    if has_index_requirement(resolved, f, decl) {
        return true;
    }
    let named_ret = decl.child(K::Ret).and_then(|ret| ret.child(K::NamedRet));
    if !names.token_records.is_empty()
        && named_ret.is_some()
        && let Kind::Tuple(results) = checked.sigs.interner.global_kind(f.ret)
        && checked
            .sigs
            .interner
            .global_list(results)
            .iter()
            .any(|ty| record_item(checked, names, *ty).is_some())
    {
        return true;
    }
    decl.child(K::Needs)
        .into_iter()
        .chain(decl.child(K::Gives))
        .flat_map(children)
        .filter_map(path)
        .any(|p| token_path(resolved, f.file, p))
        || named_ret
            .into_iter()
            .flat_map(children)
            .filter_map(path)
            .any(|p| token_path(resolved, f.file, p))
}

pub(crate) fn direct_call(node: Node<'_>) -> Option<Node<'_>> {
    match node.kind() {
        K::CallExpr | K::MethodCall => Some(node),
        K::ExprStmt | K::LetStmt | K::WithPerms => node
            .children()
            .find(|child| matches!(child.kind(), K::CallExpr | K::MethodCall | K::WithPerms))
            .and_then(direct_call),
        _ => None,
    }
}

/// Runtime ports stay in the ordinary signature. Source-only logical ports
/// are checked against the resource telescope before the call is admitted.
pub(crate) fn runtime_parameter(
    resolved: &Resolved,
    checked: &Checked,
    function: &FnSig,
    ty: proverb_types::Ty,
) -> bool {
    match checked.sigs.interner.global_kind(ty) {
        Kind::Std(Std::Token, _) | Kind::Unknown => false,
        Kind::Adt(id, _) => !checked.sigs.adts[&id].logical,
        Kind::Param(_) => !function.bounds.iter().any(|bound| {
            bound.receiver == ty
                && resolved
                    .world
                    .is_std_item(bound.interface, "perm", "Resource")
        }),
        _ => true,
    }
}

#[derive(Clone, Copy)]
pub(crate) struct RuntimeResult {
    pub count: usize,
    pub data: Option<(usize, proverb_types::Ty)>,
}

pub(crate) fn runtime_result(
    resolved: &Resolved,
    checked: &Checked,
    f: &FnSig,
) -> Result<RuntimeResult> {
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    if let Some(named) = decl.child(K::Ret).and_then(|ret| ret.child(K::NamedRet)) {
        let results = children(named);
        let types = match checked.sigs.interner.global_kind(f.ret) {
            Kind::Tuple(items) if results.len() != 1 => checked.sigs.interner.global_list(items),
            _ => std::slice::from_ref(&f.ret),
        };
        if results.len() != types.len() {
            return Err(unsupported(named, "this runtime token result signature"));
        }
        let mut data = None;
        for (index, (entry, &ty)) in results.iter().zip(types).enumerate() {
            if path(*entry).is_some_and(|ty| token_path(resolved, f.file, ty)) {
                continue;
            }
            if runtime_parameter(resolved, checked, f, ty) && data.replace((index, ty)).is_some() {
                return Err(unsupported(
                    *entry,
                    "an additional data result of a runtime token call",
                ));
            }
        }
        return Ok(RuntimeResult {
            count: results.len(),
            data,
        });
    }
    if unit(checked, f.ret) {
        return Ok(RuntimeResult {
            count: 0,
            data: None,
        });
    }
    let data = runtime_parameter(resolved, checked, f, f.ret).then_some((0, f.ret));
    Ok(RuntimeResult { count: 1, data })
}

/// Pure logical bodies are checked without the ordinary body call table.
pub(super) fn primitive_path(cx: &Context<'_>, segments: &[Node<'_>]) -> bool {
    let [.., receiver, member] = segments else {
        return false;
    };
    let (Some(receiver), Some(member)) = (receiver.child(K::Ident), member.child(K::Ident)) else {
        return false;
    };
    let name = member.text(cx.text);
    Primitive::named(name).is_some()
        && resolved_at(cx.resolved, cx.file, member.index()) == Some(Def::Member)
        && matches!(resolved_at(cx.resolved, cx.file, receiver.index()), Some(Def::Item(id))
            if cx.resolved.world.is_std_item(id, "perm", "Token"))
        && cx.checked.sigs.fns.iter().any(|f| {
            f.name == name
                && Primitive::of(cx.resolved, cx.checked, f).is_some()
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
            cx.generic_signature()
                .0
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

pub(super) fn token_type(cx: &mut Context<'_>, path: Node<'_>) -> Result<TokenType> {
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

fn shift_token_indices(ty: &mut TokenType, added: usize) {
    ty.location = traits::shifted(&ty.location, added as u32, 0);
    ty.contribution = traits::shifted(&ty.contribution, added as u32, 0);
}

fn exact_index(cx: &mut Context<'_>, at: Node<'_>, actual: &Term, expected: &Term) -> bool {
    if actual == expected {
        return true;
    }
    let Ok(domain) = cx.infer(actual.clone(), at) else {
        return false;
    };
    let witness = apps(cu("Eq.refl", vec![1]), [domain.clone(), actual.clone()]);
    let target = apps(
        cu("Eq", vec![1]),
        [domain, actual.clone(), expected.clone()],
    );
    cx.check(witness, target)
}

// Elaboration carries types to build dependent source results. Core checks
// whether the corresponding names are live, owned, borrowed or distinct.
#[derive(Clone)]
struct BoundToken {
    name: String,
    ty: Option<TokenType>,
    depth: usize,
}

impl BoundToken {
    fn type_at(&self, depth: usize) -> TokenType {
        let ty = self.ty.as_ref().expect("a primitive reads a typed token");
        let shift = (depth - self.depth) as u32;
        TokenType {
            carrier: ty.carrier.clone(),
            location: traits::shifted(&ty.location, shift, 0),
            contribution: traits::shifted(&ty.contribution, shift, 0),
        }
    }

    fn matches(&self, cx: &mut Context<'_>, at: Node<'_>, expected: &TokenType) -> bool {
        if self
            .ty
            .as_ref()
            .is_none_or(|ty| ty.carrier != expected.carrier)
        {
            return false;
        }
        let actual = self.type_at(cx.parameters.len());
        exact_index(cx, at, &actual.location, &expected.location)
            && exact_index(cx, at, &actual.contribution, &expected.contribution)
    }
}

#[derive(Clone, PartialEq, Eq)]
struct ScopedToken {
    mode: Mode,
    scope: Option<u32>,
    order: usize,
    unnamed: bool,
    record_owner: Option<Rc<str>>,
}

type LiveTokens = BTreeMap<String, ScopedToken>;

#[derive(Clone, Default)]
struct Bindings {
    tokens: BTreeMap<u32, BoundToken>,
    unnamed: Vec<BoundToken>,
    field_arguments: BTreeMap<u32, BoundToken>,
    branch: Option<Vec<(u32, Option<BoundToken>)>>,
    live: Option<LiveTokens>,
    unnamed_records: BTreeSet<String>,
    next_order: usize,
}

impl Bindings {
    fn new() -> Self {
        Self::default()
    }

    fn get(&self, binding: &u32) -> Option<&BoundToken> {
        self.tokens.get(binding)
    }

    fn insert(&mut self, binding: u32, token: BoundToken) {
        let previous = self.tokens.insert(binding, token);
        if let Some(changes) = &mut self.branch {
            changes.push((binding, previous));
        }
    }

    fn select(
        &self,
        cx: &mut Context<'_>,
        at: Node<'_>,
        expected: &TokenType,
        eligible: impl Fn(&ScopedToken, &str, Option<u32>) -> bool,
    ) -> Option<&str> {
        let live = self.live.as_ref()?;
        self.tokens
            .iter()
            .map(|(&source, token)| (Some(source), token))
            .chain(self.unnamed.iter().map(|token| (None, token)))
            .filter_map(|(source, token)| {
                let binding = live.get(&token.name)?;
                (eligible(binding, &token.name, source) && token.matches(cx, at, expected))
                    .then_some(((source.is_none(), binding.order), token.name.as_str()))
            })
            .max_by_key(|(rank, _)| *rank)
            .map(|(_, name)| name)
    }

    fn start_tracking(&mut self, entry: Option<&Header>) {
        let contract = entry
            .and_then(|entry| entry.declaration.definition.token_contract.as_ref())
            .into_iter();
        let mut live: LiveTokens = contract
            .flat_map(|contract| contract.needs.iter().map(|p| (&p.name, p.mode)))
            .enumerate()
            .map(|(order, (name, mode))| {
                (
                    name.clone(),
                    ScopedToken {
                        mode,
                        scope: None,
                        order,
                        unnamed: false,
                        record_owner: None,
                    },
                )
            })
            .collect();
        if let Some(header) = entry {
            for parameter in &header.record_parameters {
                if parameter.layout.shared_permission().is_some() {
                    live.insert(
                        record::name(parameter.binding),
                        ScopedToken {
                            mode: Mode::Shr,
                            scope: None,
                            order: live.len(),
                            unnamed: false,
                            record_owner: None,
                        },
                    );
                }
            }
            let order = live.len();
            for parameter in &header.record_needs {
                live.insert(
                    record::name(parameter.binding),
                    ScopedToken {
                        mode: parameter.layout.mode,
                        scope: None,
                        order: order + parameter.position,
                        unnamed: header.explicit_needs[parameter.position].label.is_none(),
                        record_owner: None,
                    },
                );
            }
            self.next_order = order + header.explicit_needs.len();
        } else {
            self.next_order = live.len();
        }
        self.live = Some(live);
    }

    fn track(&mut self, calls: &Calls<'_>, scope: Option<u32>, stmt: &Stmt) {
        use proverb_core::TokenRecordStep;

        let Some(live) = &mut self.live else {
            return;
        };
        let step = match stmt {
            Stmt::Block(steps) => {
                for step in steps {
                    self.track(calls, scope, step);
                }
                return;
            }
            Stmt::TokenStep(step) => step.as_ref(),
            _ => return,
        };
        let mut introduce =
            |live: &mut LiveTokens, name: &str, mode, record_owner: Option<&str>| {
                live.insert(
                    name.to_owned(),
                    ScopedToken {
                        mode,
                        scope,
                        order: self.next_order,
                        unnamed: self.unnamed_records.contains(name),
                        record_owner: record_owner.map(Rc::from),
                    },
                );
                self.next_order += 1;
            };
        let (call, arguments, results) = match step {
            TokenStep::Create(_, _, _, _, result)
            | TokenStep::Record(
                TokenRecordStep::Take(_, _, result) | TokenRecordStep::PackAs(result, ..),
            ) => {
                introduce(live, result, Mode::Val, None);
                return;
            }
            TokenStep::Record(
                TokenRecordStep::Borrow(root, _, result)
                | TokenRecordStep::BorrowAs(root, _, _, result, Mode::Shr),
            ) => {
                introduce(live, result, Mode::Shr, Some(root));
                return;
            }
            TokenStep::Record(
                TokenRecordStep::BorrowMut(root, _, result)
                | TokenRecordStep::BorrowAs(root, _, _, result, Mode::Mut),
            ) => {
                introduce(live, result, Mode::Mut, Some(root));
                return;
            }
            TokenStep::Record(
                TokenRecordStep::Put(_, _, input)
                | TokenRecordStep::Release(input)
                | TokenRecordStep::Unpack(input)
                | TokenRecordStep::End(input),
            ) => {
                live.remove(input);
                return;
            }
            TokenStep::Transfer(input, _, result)
            | TokenStep::Update(input, _, _, result)
            | TokenStep::Record(TokenRecordStep::Move(input, result)) => {
                if live.remove(input).is_some() {
                    introduce(live, result, Mode::Val, None);
                }
                return;
            }
            TokenStep::Split(input, _, _, first, second) => {
                if live.remove(input).is_some() {
                    introduce(live, first, Mode::Val, None);
                    introduce(live, second, Mode::Val, None);
                }
                return;
            }
            TokenStep::Join(first, second, result) => {
                let first = live.remove(first);
                let second = live.remove(second);
                if first.is_some() && second.is_some() {
                    introduce(live, result, Mode::Val, None);
                }
                return;
            }
            TokenStep::Call(name, _, arguments, results)
            | TokenStep::RuntimeCall(_, name, _, _, arguments, results)
            | TokenStep::CallInstance(CallTarget::Function(name, ..), _, arguments, results)
            | TokenStep::RuntimeCallInstance(
                _,
                CallTarget::Function(name, ..),
                _,
                _,
                arguments,
                results,
            ) => (
                std::borrow::Cow::Borrowed(name.as_str()),
                arguments,
                results,
            ),
            TokenStep::CallInstance(
                CallTarget::Member(application, member, ..),
                _,
                arguments,
                results,
            )
            | TokenStep::RuntimeCallInstance(
                _,
                CallTarget::Member(application, member, ..),
                _,
                _,
                arguments,
                results,
            ) => (
                std::borrow::Cow::Owned(format!("{}::{member}", application.name)),
                arguments,
                results,
            ),
            _ => return,
        };
        for argument in arguments {
            if let LArg::Own(token) = argument {
                live.remove(token);
            }
        }
        if let Some(contract) = calls.headers.values().find_map(|header| {
            let definition = &header.declaration.definition;
            (definition.name == call)
                .then_some(definition.token_contract.as_ref())
                .flatten()
        }) {
            let first_permission =
                results.len() - contract.gives.len() - contract.record_gives.len();
            for name in &results[first_permission..] {
                introduce(live, name, Mode::Val, None);
            }
        }
    }

    fn append_contract_outputs(
        &self,
        cx: &mut Context<'_>,
        at: Node<'_>,
        entry: &Header,
        depth_at_entry: usize,
        logical: &[Term],
        names: &mut Vec<String>,
    ) -> Result<()> {
        let count = entry.token_give_count();
        if count == 0 {
            return Ok(());
        }
        let contract = entry
            .declaration
            .definition
            .token_contract
            .as_ref()
            .unwrap();
        let depth = cx.parameters.len();
        let images = (0..depth_at_entry)
            .map(|slot| Term::Bound {
                index: (depth - 1 - slot) as u32,
            })
            .chain(logical.iter().cloned())
            .collect::<Vec<_>>();
        for expected in &contract.gives[contract.gives.len() - count..] {
            let expected = record::instantiate_token_type(cx, at, expected, &images)?;
            let found = self.select(cx, at, &expected, |binding, name, _| {
                binding.mode == Mode::Val && names.iter().all(|taken| taken != name)
            });
            let Some(found) = found else {
                return Err(Box::new(Diagnostic::new(
                    codes::PERMISSION_NOT_IN_SCOPE,
                    "this return needs a live owned token",
                    at.span(),
                    "no available token matches the declared permission",
                )));
            };
            names.push(found.to_owned());
        }
        Ok(())
    }
}

fn mutable_token_place(cx: &Context<'_>, source: u32) -> bool {
    cx.checked.bodies[cx.function_id().0 as usize]
        .as_ref()
        .and_then(|body| body.locals.get(&source))
        .is_some_and(|binding| binding.mutable)
}

fn immutable_token_place(value: Node<'_>) -> Box<Diagnostic> {
    Box::new(Diagnostic::new(
        proverb_types::codes::NOT_MUTABLE,
        "this token place cannot be borrowed exclusively",
        value.span(),
        "the token must be mutable or already held by `&mut`",
    ))
}

fn argument<'a>(
    cx: &Context<'_>,
    mut value: Node<'_>,
    mode: Mode,
    bound: &'a Bindings,
) -> Result<&'a BoundToken> {
    if value.kind() == K::RefExpr {
        if mode == Mode::Val || value.child(K::Mut).is_some() != (mode == Mode::Mut) {
            return Err(cx.mismatch(value));
        }
        value = one(value)?;
    } else if mode == Mode::Mut {
        return Err(cx.mismatch(value));
    }
    if mode != Mode::Val
        && let Some(token) = bound.field_arguments.get(&value.index())
    {
        return Ok(token);
    }
    let name = if value.kind() == K::Ident {
        Some(value)
    } else {
        let mut segments = value.children().filter(|n| n.kind() == K::PathSeg);
        if value.kind() == K::PathExpr
            && let Some(segment) = segments.next()
            && segments.next().is_none()
        {
            segment.child(K::Ident)
        } else {
            None
        }
    };
    if let Some(name) = name
        && let Some(Def::Local(local)) = resolved_at(cx.resolved, cx.file, name.index())
        && let Some(name) = bound.get(&local.decl)
    {
        if mode == Mode::Mut && !mutable_token_place(cx, local.decl) {
            return Err(immutable_token_place(value));
        }
        return Ok(name);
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
    Runtime,
    Record,
}

enum Destination<'a> {
    Discard,
    Bind(Node<'a>),
    Return(&'a [Output]),
    Runtime {
        pattern: Option<Node<'a>>,
        place: Place,
        arguments: Vec<Arg>,
        tail: Option<u32>,
    },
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

pub(crate) fn local_index_name(declaration: u32) -> String {
    format!("$named logical result {declaration}")
}

fn bind_outputs(
    cx: &mut Context<'_>,
    call: Node<'_>,
    bound: &mut Bindings,
    destination: &Destination<'_>,
    shapes: &[Output],
    types: TokenCallResults,
    trailing_logical: usize,
) -> Result<BoundOutputs> {
    let output_bindings = match destination {
        Destination::Discard if shapes.contains(&Output::Logical) => {
            return Err(unsupported(call, "a discarded logical resource result"));
        }
        Destination::Bind(pattern) if shapes.is_empty() && pattern.kind() == K::WildPat => vec![],
        Destination::Bind(pattern)
        | Destination::Runtime {
            pattern: Some(pattern),
            ..
        } => {
            let pattern = *pattern;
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
        Destination::Return(expected) if *expected != shapes => {
            return Err(cx.mismatch(call));
        }
        _ => vec![None; shapes.len()],
    };
    let logical_count = types.logical.len();
    let depth = cx.parameters.len() + logical_count + trailing_logical;
    let mut domains = types.logical.into_iter();
    let mut token_types = types.tokens.into_iter();
    let mut logical_names = Vec::with_capacity(logical_count);
    let mut token_names = Vec::with_capacity(shapes.len() - logical_count);
    for (position, (kind, binding)) in shapes.iter().zip(output_bindings).enumerate() {
        let index_binding = |binding: u32| {
            let body = cx.checked.bodies[cx.function_id().0 as usize].as_ref()?;
            let local = body.locals.get(&binding)?;
            let types = proverb_types::View {
                global: &cx.checked.sigs.interner,
                local: &body.local,
            };
            let Kind::Adt(item, _) = types.kind(local.ty) else {
                return None;
            };
            cx.names
                .logical_types
                .contains_key(&item)
                .then(|| local_index_name(binding))
        };
        let name = matches!(kind, Output::Logical)
            .then(|| binding.and_then(index_binding))
            .flatten()
            .unwrap_or_else(|| format!("$resource result {} {position}", call.index()));
        match kind {
            Output::Runtime | Output::Record => {}
            Output::Logical => {
                if let Some(binding) = binding {
                    cx.resource_index_sources.insert(binding, name.clone());
                }
                cx.parameters
                    .push((binding.unwrap_or(u32::MAX), domains.next().unwrap()));
                logical_names.push(name);
            }
            Output::Token => {
                if let Some(binding) = binding {
                    bound.insert(
                        binding,
                        BoundToken {
                            name: name.clone(),
                            ty: token_types.next(),
                            depth,
                        },
                    );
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
    schemas: &'a record::Schemas,
    scope: Scope,
    witness_depth: usize,
    track_token_types: bool,
}

struct ProofInputs<'a> {
    requested: &'a BTreeSet<u32>,
    captures: &'a BTreeMap<usize, String>,
}

struct SourceCall<'a> {
    destination: Destination<'a>,
    contract_binds: Option<Node<'a>>,
    proof_inputs: Option<&'a ProofInputs<'a>>,
    record_ports: Option<(&'a mut record::Records, &'a mut record::Loans)>,
}

fn implicit_token_call(cx: &Context<'_>, calls: &Calls<'_>, node: Node<'_>) -> bool {
    let Some(body) = cx.checked.bodies[cx.function_id().0 as usize].as_ref() else {
        return false;
    };
    let call = match node.kind() {
        K::CallExpr | K::MethodCall | K::WithPerms => Some(node),
        K::ExprStmt | K::LetStmt => node
            .children()
            .find(|child| matches!(child.kind(), K::CallExpr | K::MethodCall | K::WithPerms)),
        _ => None,
    };
    call.and_then(|call| {
        if call.kind() == K::WithPerms {
            call.child(K::NamedPerms)?;
            direct_call(call)
        } else {
            Some(call)
        }
    })
    .and_then(|call| body.calls.get(&call.index()))
    .and_then(|target| calls.headers.get(&target.function.0))
    .is_some_and(|header| {
        !header.record_needs.is_empty()
            || header
                .explicit_needs
                .iter()
                .any(|need| need.token_mode().is_some())
    })
}

fn select_token_input<'a>(
    cx: &mut Context<'_>,
    call: Node<'_>,
    bound: &Bindings,
    supplied: impl Iterator<Item = &'a LArg> + Clone,
    expected: &TokenType,
    mode: Mode,
) -> Result<LArg> {
    let body = (mode == Mode::Mut)
        .then(|| cx.checked.bodies[cx.function_id().0 as usize].as_ref())
        .flatten();
    let selected = bound.select(cx, call, expected, |binding, token, source| {
        let usable = match (mode, binding.mode) {
            (Mode::Val, held) => held == Mode::Val,
            (Mode::Shr, _) | (Mode::Mut, Mode::Mut) => true,
            (Mode::Mut, Mode::Shr) => false,
            (Mode::Mut, Mode::Val) => source
                .and_then(|source| body?.locals.get(&source))
                .is_some_and(|local| local.mutable),
        };
        usable
            && !supplied.clone().any(|argument| match argument {
                LArg::Own(name) | LArg::Mut(name) => name == token,
                LArg::Shr(name) => mode != Mode::Shr && name == token,
            })
    });
    let Some(name) = selected else {
        return Err(Box::new(Diagnostic::new(
            codes::PERMISSION_NOT_IN_SCOPE,
            "no live token matches this call's required permission",
            call.span(),
            "this call needs a token with the declared type and borrow mode",
        )));
    };
    Ok(match mode {
        Mode::Val => LArg::Own(name.to_owned()),
        Mode::Shr => LArg::Shr(name.to_owned()),
        Mode::Mut => LArg::Mut(name.to_owned()),
    })
}

fn reserve_record(
    reserved: &mut BTreeMap<u32, Mode>,
    root: u32,
    mode: Mode,
    at: Node<'_>,
) -> Result<()> {
    if reserved
        .insert(root, mode)
        .is_some_and(|previous| previous != Mode::Shr || mode != Mode::Shr)
    {
        return Err(Box::new(Diagnostic::new(
            codes::PERMISSION_NOT_IN_SCOPE,
            "two arguments overlap the same permission record",
            at.span(),
            "an exclusive borrow or transfer cannot share the same record with another argument",
        )));
    }
    Ok(())
}

fn infer_direct_token_indices<'s>(
    cx: &mut Context<'_>,
    signature: &TokenContract,
    written: impl IntoIterator<Item = (usize, Node<'s>, Mode)>,
    bound: &Bindings,
    values: &mut [Option<Term>],
) -> Result<()> {
    for (slot, at, mode) in written {
        let formal = &signature.needs[slot].ty;
        let token = argument(cx, at, mode, bound)?;
        if token.ty.is_none() {
            continue;
        }
        let actual = token.type_at(cx.parameters.len());
        for (pattern, evidence) in [
            (&formal.location, actual.location),
            (&formal.contribution, actual.contribution),
        ] {
            infer_argument_index(cx, at, signature.domains.len(), pattern, evidence, values)?;
        }
    }
    Ok(())
}

fn infer_argument_index(
    cx: &mut Context<'_>,
    site: Node<'_>,
    depth: usize,
    pattern: &Term,
    evidence: Term,
    values: &mut [Option<Term>],
) -> Result<()> {
    let Term::Bound { index } = pattern else {
        return Ok(());
    };
    // Logical generics are the first entries after the model and witness telescope.
    let Some(position) = depth.checked_sub(*index as usize + 1) else {
        return Ok(());
    };
    assign_argument_index(cx, site, position, evidence, values)
}

fn assign_argument_index(
    cx: &mut Context<'_>,
    site: Node<'_>,
    position: usize,
    evidence: Term,
    values: &mut [Option<Term>],
) -> Result<()> {
    let Some(value) = values.get_mut(position) else {
        return Ok(());
    };
    if let Some(previous) = value {
        if !exact_index(cx, site, previous, &evidence) {
            return Err(Box::new(Diagnostic::new(
                codes::PERMISSION_NOT_IN_SCOPE,
                "the written token arguments disagree on a logical parameter",
                site.span(),
                "this argument supplies a different index",
            )));
        }
    } else {
        *value = Some(evidence);
    }
    Ok(())
}

fn named_resource_index(cx: &Context<'_>, name: &str) -> Option<Term> {
    let declaration = cx.scope().and_then(|function| {
        function
            .generics
            .iter()
            .find(|parameter| parameter.kind == GenericKind::Logical && parameter.name == name)
            .map(|parameter| parameter.decl)
    });
    cx.parameters
        .iter()
        .rev()
        .position(|(binding, _)| {
            Some(*binding) == declaration
                || cx
                    .resource_index_sources
                    .get(binding)
                    .is_some_and(|source| source == name)
        })
        .map(|index| Term::Bound {
            index: index as u32,
        })
}

fn index_argument(
    calls: &Calls<'_>,
    cx: &Context<'_>,
    at: Node<'_>,
    value: &Term,
) -> Result<proverb_core::Term> {
    resource_index_argument(calls.headers.get(&cx.function_id().0), cx, at, value)
}

fn resource_index_argument(
    header: Option<&Header>,
    cx: &Context<'_>,
    at: Node<'_>,
    value: &Term,
) -> Result<proverb_core::Term> {
    let Term::Bound { index } = value else {
        return Err(unsupported(
            at,
            "a resource index that is not a logical binder",
        ));
    };
    let position = cx
        .parameters
        .len()
        .checked_sub(*index as usize + 1)
        .ok_or_else(|| cx.mismatch(at))?;
    let (binding, _) = &cx.parameters[position];
    let name = cx
        .resource_index_sources
        .get(binding)
        .or_else(|| {
            let header = header?;
            let signature = header.declaration.definition.token_contract.as_ref()?;
            signature
                .index_inputs
                .get(position.checked_sub(header.witness_depth)?)
        })
        .ok_or_else(|| unsupported(at, "an index without a checked resource binder"))?;
    Ok(proverb_core::Term::Var(name.clone()))
}

fn call_indices(
    calls: &Calls<'_>,
    cx: &mut Context<'_>,
    call: Node<'_>,
    callee: &FnSig,
    signature: &TokenContract,
) -> Result<Vec<(proverb_core::Term, Term)>> {
    if signature.index_inputs.is_empty() || callee.trait_owner.is_none() {
        return Ok(vec![]);
    }
    let qualifier = call
        .child(K::QualifiedExpr)
        .and_then(|q| q.children().filter(|n| n.kind().is_type_node()).nth(1))
        .ok_or_else(|| {
            unsupported(
                call,
                "an indexed resource member without an explicit qualifier",
            )
        })?;
    let interface = callee.trait_owner.ok_or_else(|| cx.mismatch(qualifier))?;
    let parameters = &cx.checked.sigs.traits[&interface].generics;
    let arguments = trait_arguments(qualifier);
    if arguments.len() != parameters.len() {
        return Err(cx.mismatch(qualifier));
    }
    arguments
        .into_iter()
        .zip(parameters)
        .filter(|(_, formal)| ledger_generic(formal))
        .map(|(argument, _)| {
            let value = cx.expr(argument)?;
            Ok((index_argument(calls, cx, argument, &value)?, value))
        })
        .collect()
}

fn implementing_type<'a>(
    resolved: &'a Resolved,
    checked: &Checked,
    f: &FnSig,
) -> (FileId, Node<'a>) {
    let owner = &checked.sigs.impls[f.owner.expect("a concrete law").0 as usize];
    let ty = resolved
        .world
        .file(owner.file)
        .parsed
        .tree
        .node(owner.node)
        .children()
        .filter(|part| part.kind().is_type_node())
        .nth(1)
        .expect("a checked trait receiver");
    (owner.file, ty)
}

fn qualified_permission_indices(
    cx: &mut Context<'_>,
    call: Node<'_>,
    callee: &FnSig,
    values: &mut [Option<Term>],
) -> Result<()> {
    let Some(receiver) = call
        .child(K::QualifiedExpr)
        .and_then(|node| node.children().find(|part| part.kind().is_type_node()))
    else {
        return Ok(());
    };
    let (owner_file, implementing_type) = implementing_type(cx.resolved, cx.checked, callee);
    let formals = implementing_type
        .child(K::ValueArgs)
        .map(children)
        .unwrap_or_default();
    let written = receiver
        .child(K::ValueArgs)
        .map(children)
        .unwrap_or_default();
    if formals.len() != written.len() {
        return Err(cx.mismatch(receiver));
    }
    let depth = values.len();
    for (formal, argument) in formals.into_iter().zip(written) {
        let name = formal
            .child(K::PathSeg)
            .and_then(|segment| segment.child(K::Ident));
        let position = name
            .and_then(|name| resolved_at(cx.resolved, owner_file, name.index()))
            .and_then(|binding| match binding {
                Def::Local(local) => callee
                    .generics
                    .iter()
                    .filter(|p| p.kind == GenericKind::Logical)
                    .position(|p| p.decl == local.decl),
                _ => None,
            })
            .filter(|position| *position < depth)
            .ok_or_else(|| {
                unsupported(
                    receiver,
                    "a qualified permission index that is not a declared parameter",
                )
            })?;
        let term = cx.expr(argument)?;
        let formal = Term::Bound {
            index: (depth - 1 - position) as u32,
        };
        infer_argument_index(cx, argument, depth, &formal, term, values)?;
    }
    Ok(())
}

fn call(
    calls: &Calls<'_>,
    cx: &mut Context<'_>,
    expression: Node<'_>,
    bound: &mut Bindings,
    source: SourceCall<'_>,
) -> Result<ResourceCall> {
    let SourceCall {
        destination,
        contract_binds,
        proof_inputs: inputs,
        mut record_ports,
    } = source;
    if let Some((records, loans)) = &mut record_ports {
        loans.arguments(cx, expression, records, bound)?;
    }
    let named = expression.child(K::NamedPerms);
    let (call, positional) = if expression.kind() == K::WithPerms {
        let call = direct_call(expression)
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
    let selected = &cx.checked.sigs.fns[target.function.0 as usize];
    let concrete_law = concrete_fungible_law(cx.resolved, cx.checked, selected);
    let declaration_id = call_signature(cx.resolved, cx.checked, target.function);
    let callee = &cx.checked.sigs.fns[declaration_id.0 as usize];
    if let Some(primitive) = Primitive::of(cx.resolved, cx.checked, callee) {
        if !positional.is_empty() || named.is_some() {
            return Err(cx.mismatch(expression));
        }
        let result = primitive.lower(calls, cx, call, body, target, bound, destination, inputs);
        bound.field_arguments.clear();
        return result;
    }
    let header = calls
        .headers
        .get(&declaration_id.0)
        .ok_or_else(|| unsupported(call, "a call to this function from a token helper"))?;
    if !callee.resource_step && !matches!(&destination, Destination::Runtime { .. }) {
        return Err(unsupported(
            call,
            "a runtime call inside an erased resource step",
        ));
    }
    let declaration = &header.declaration;
    let signature = declaration.definition.token_contract.as_ref().unwrap();
    if header.record_result.is_some()
        && !matches!(
            destination,
            Destination::Bind(_)
                | Destination::Return(_)
                | Destination::Runtime {
                    pattern: Some(_),
                    ..
                }
                | Destination::Runtime { tail: Some(_), .. }
        )
    {
        return Err(unsupported(
            call,
            "a token record result without an owned local binding",
        ));
    }
    let declared_needs = &header.explicit_needs;
    if named.is_none()
        && expression.kind() == K::WithPerms
        && positional.len() != declared_needs.len()
    {
        return Err(Box::new(
            Diagnostic::new(
                codes::PERMISSION_NOT_IN_SCOPE,
                "this call needs the full positional permission list",
                expression.span(),
                format!("expected {} contract arguments", declared_needs.len()),
            )
            .help("pass all entries in declaration order or use names to omit entries"),
        ));
    }
    let explicit = if let Some(named) = named {
        let labels = declared_needs
            .iter()
            .map(|param| param.label.as_deref())
            .collect::<Vec<_>>();
        crate::permissions::contract_labels(named, cx.text, &labels)?
            .into_iter()
            .map(|entry| entry.map(one).transpose())
            .collect::<Result<Vec<_>>>()?
    } else {
        let mut slots: Vec<_> = positional.into_iter().map(Some).collect();
        slots.resize(declared_needs.len(), None);
        slots
    };
    let token_needs = || {
        explicit
            .iter()
            .copied()
            .zip(declared_needs)
            .filter_map(|(value, param)| param.token_mode().map(|mode| (value, mode)))
    };
    let name = declaration.definition.name.clone();
    let (mut indices, mut logical): (Vec<_>, Vec<_>) =
        call_indices(calls, cx, call, callee, signature)?
            .into_iter()
            .unzip();
    let generic = !declaration.parameters.is_empty()
        || !declaration.bounds.is_empty()
        || !signature.index_inputs.is_empty();
    let (ordinary, member) = if generic {
        let types = crate::lower::Types {
            sigs: &cx.checked.sigs,
            names: cx.names,
            local: Some(&body.local),
            parameters: &cx.scope().expect("the caller's signature").generics,
            never_type_used: &cx.names.never_type_used,
        };
        let arguments = target
            .arguments
            .iter()
            .zip(&selected.generics)
            .filter(|(_, parameter)| parameter.kind == GenericKind::Type)
            .map(|(ty, _)| {
                types
                    .core_ty(*ty)
                    .ok_or_else(|| unsupported(call, "this resource call's type argument"))
            })
            .collect::<Result<Vec<_>>>()?;
        let member = if concrete_law {
            None
        } else {
            types.member_target(selected, &arguments, indices.clone(), call.span())?
        };
        let ordinary = if let Some(CallTarget::Member(application, _, types, _)) = &member {
            std::iter::once(application.receiver.clone())
                .chain(application.types.iter().cloned())
                .chain(types.iter().cloned())
                .collect()
        } else {
            arguments
        };
        (ordinary, member)
    } else {
        (vec![], None)
    };
    let written = call.child(K::Args).map(children).unwrap_or_default();
    let explicit_receiver = callee.receiver.is_some() && call.kind() != K::MethodCall;
    let arguments = written
        .get(usize::from(explicit_receiver)..)
        .filter(|arguments| arguments.len() == callee.params.len())
        .ok_or_else(|| cx.mismatch(call))?;
    let mut transfer = record::Transfer::default();
    let mut qualified_indices = Vec::new();
    if concrete_law {
        qualified_indices.resize(
            callee
                .generics
                .iter()
                .filter(|p| p.kind == GenericKind::Logical)
                .count(),
            None,
        );
        qualified_permission_indices(cx, call, callee, &mut qualified_indices)?;
    }
    if callee
        .generics
        .iter()
        .any(|p| p.kind == GenericKind::Logical)
    {
        let owner_generics = member_owner(cx.resolved, cx.checked, callee).map_or_else(
            || {
                callee
                    .owner
                    .map_or(0, |id| cx.checked.sigs.impls[id.0 as usize].generics.len())
            },
            |(outer, _, _)| outer,
        );
        let method_generics = &callee.generics[owner_generics..];
        let written = call
            .child(K::GenericArgs)
            .or_else(|| {
                children(call).first().and_then(|path| {
                    path.child(K::GenericArgs).or_else(|| {
                        path.children()
                            .filter(|n| n.kind() == K::PathSeg)
                            .last()?
                            .child(K::GenericArgs)
                    })
                })
            })
            .map(children)
            .unwrap_or_default();
        if written.len() == method_generics.len()
            && callee.generics[..owner_generics]
                .iter()
                .all(|generic| generic.kind == GenericKind::Type)
        {
            for (value, parameter) in written.into_iter().zip(method_generics) {
                if parameter.kind == GenericKind::Logical {
                    logical.push(cx.expr(value)?);
                }
            }
            if !signature.index_inputs.is_empty()
                && let Some((records, _)) = &record_ports
            {
                let types = proverb_types::View {
                    global: &cx.checked.sigs.interner,
                    local: &body.local,
                };
                if target
                    .arguments
                    .iter()
                    .any(|&ty| matches!(types.kind(ty), proverb_types::Kind::LocalIndex(..)))
                {
                    let mut values = logical.iter().cloned().map(Some).collect::<Vec<_>>();
                    record::infer_record_indices(
                        cx,
                        header,
                        arguments,
                        &explicit,
                        records,
                        &mut values,
                    )?;
                }
            }
        } else {
            let parameters: Vec<_> = callee
                .generics
                .iter()
                .enumerate()
                .filter(|(_, parameter)| parameter.kind == GenericKind::Logical)
                .collect();
            let mut values = parameters
                .iter()
                .map(|(position, _)| {
                    position
                        .checked_sub(owner_generics)
                        .and_then(|position| written.get(position))
                        .map(|value| cx.expr(*value))
                        .transpose()
                })
                .collect::<Result<Vec<_>>>()?;
            for (value, index) in values.iter_mut().zip(std::mem::take(&mut logical)) {
                *value = Some(index);
            }
            for (value, qualified) in values.iter_mut().zip(qualified_indices) {
                if let Some(qualified) = qualified {
                    *value = Some(qualified);
                }
            }
            if !signature.index_inputs.is_empty() || values.iter().any(Option::is_none) {
                let mut fixed_by_tokens: Vec<_> = arguments
                    .iter()
                    .copied()
                    .zip(&callee.params)
                    .filter(|(_, parameter)| token(cx.checked, parameter.ty))
                    .enumerate()
                    .map(|(slot, (value, parameter))| (slot, value, mode(parameter.mode)))
                    .collect();
                let first_need = fixed_by_tokens.len();
                fixed_by_tokens.extend(token_needs().enumerate().filter_map(
                    |(slot, (value, mode))| value.map(|value| (first_need + slot, value, mode)),
                ));
                infer_direct_token_indices(cx, signature, fixed_by_tokens, bound, &mut values)?;
                if let Some((records, _)) = &record_ports {
                    record::infer_record_indices(
                        cx,
                        header,
                        arguments,
                        &explicit,
                        records,
                        &mut values,
                    )?;
                }
            }
            logical = parameters
                .into_iter()
                .zip(values)
                .map(|((_, parameter), value)| {
                    value.ok_or_else(|| {
                        Box::new(
                            Diagnostic::new(
                                codes::PERMISSION_NOT_IN_SCOPE,
                                format!(
                                    "the call does not determine logical parameter `{}`",
                                    parameter.name
                                ),
                                call.span(),
                                "a logical argument is missing",
                            )
                            .help(
                                "write the generic argument or pass a token whose type supplies it",
                            ),
                        )
                    })
                })
                .collect::<Result<Vec<_>>>()?;
        }
    }
    if member.is_none() && !signature.index_inputs.is_empty() {
        let prefix = logical
            .get(..signature.index_inputs.len())
            .ok_or_else(|| cx.mismatch(call))?;
        indices = prefix
            .iter()
            .map(|value| index_argument(calls, cx, call, value))
            .collect::<Result<_>>()?;
    }
    let mut tokens = vec![];
    let supply = |cx: &Context<'_>, value, mode| {
        let name = argument(cx, value, mode, bound)?.name.clone();
        Ok::<_, Box<Diagnostic>>(match mode {
            Mode::Val => LArg::Own(name),
            Mode::Shr => LArg::Shr(name),
            Mode::Mut => LArg::Mut(name),
        })
    };
    for (value, p) in arguments.iter().copied().zip(&callee.params) {
        if token(cx.checked, p.ty) {
            tokens.push(supply(cx, value, mode(p.mode))?);
        } else if record_item(cx.checked, cx.names, p.ty).is_some() {
            // Token record ports are supplied from their fields below.
        } else if callee.resource_step || !runtime_parameter(cx.resolved, cx.checked, callee, p.ty)
        {
            if let Some(inputs) = inputs
                && p.proof_type.is_some()
                && inputs.requested.contains(&value.index())
            {
                let depth = cx.parameters.len() - calls.witness_depth;
                let domain = proverb_core::token_call_argument_type(
                    calls.program,
                    &calls.scope,
                    declaration,
                    TokenCallInputs {
                        types: &ordinary,
                        indices: &indices,
                        logical: &logical,
                        record_fields: &[],
                        depth,
                    },
                )
                .map_err(|_| cx.mismatch(value))?;
                let family = runtime_body::proof_predicate(
                    &cx.parameters,
                    calls.witness_depth,
                    inputs.captures,
                    &domain,
                    value,
                )?;
                let site = value.index();
                transfer
                    .steps
                    .push(Stmt::TokenStep(Box::new(TokenStep::ImportProof(
                        site.to_string(),
                        format!("$resource proof argument {site}"),
                        family,
                    ))));
                for argument in &mut logical {
                    *argument = traits::shifted(argument, 1, 0);
                }
                cx.parameters.push((u32::MAX, domain));
                logical.push(Term::Bound { index: 0 });
            } else {
                logical.push(cx.expr(value)?);
            }
        }
    }
    let contract_start = tokens.len();
    let mut explicit_tokens = token_needs()
        .map(|(value, mode)| value.map(|value| supply(cx, value, mode)).transpose())
        .collect::<Result<Vec<_>>>()?;
    let mut record_fields = Vec::new();
    let mut record_arguments = Vec::new();
    if let Some((records, loans)) = &mut record_ports {
        let mut reserved = BTreeMap::new();
        for parameter in &header.record_parameters {
            let value = arguments[parameter.position];
            let place = if value.kind() == K::RefExpr {
                one(value)?
            } else {
                value
            };
            let binding = record::local_binding(cx, place)?;
            if parameter.layout.shared_permission().is_some() {
                let (root, local) = records.read(binding).ok_or_else(|| cx.mismatch(value))?;
                reserve_record(&mut reserved, root, Mode::Shr, value)?;
                let (arg, fields) = local.shared_arguments(root, cx.parameters.len());
                record_arguments.push(arg);
                record_fields.extend(fields);
                continue;
            }
            let local = if parameter.layout.mode != Mode::Val {
                let (binding, local) = records.read(binding).ok_or_else(|| cx.mismatch(value))?;
                local.borrow(
                    binding,
                    call.index(),
                    cx.parameters.len(),
                    parameter.layout.mode,
                    loans,
                    &mut logical,
                    &mut tokens,
                );
                local
            } else {
                let local = records.owned(binding, value)?;
                reserve_record(&mut reserved, binding, Mode::Val, value)?;
                local.extract(binding, value, cx.parameters.len(), &mut transfer);
                logical.append(&mut transfer.logical);
                tokens.extend(transfer.tokens.drain(..).map(LArg::Own));
                local
            };
            for index in local.indices_at(cx.parameters.len()) {
                logical.push(index);
                let equality = proverb_core::token_call_argument_type(
                    calls.program,
                    &calls.scope,
                    declaration,
                    TokenCallInputs {
                        types: &ordinary,
                        indices: &indices,
                        logical: &logical,
                        record_fields: &[],
                        depth: cx.parameters.len() - calls.witness_depth,
                    },
                )
                .map_err(|_| cx.mismatch(value))?;
                logical.push(prove_index_equality(cx, value, &equality)?);
            }
        }
        let substituted = header
            .record_needs
            .iter()
            .any(|parameter| explicit[parameter.position].is_none())
            .then(|| Substitution {
                types: declaration
                    .parameters
                    .iter()
                    .map(|parameter| parameter.name.clone())
                    .zip(ordinary.iter().cloned())
                    .collect(),
                indices: signature
                    .index_inputs
                    .iter()
                    .cloned()
                    .zip(indices.iter().cloned())
                    .collect(),
            });
        let mut selected = BTreeMap::new();
        for parameter in &header.record_needs {
            let Some(value) = explicit[parameter.position] else {
                continue;
            };
            let mode = parameter.layout.mode;
            let root = if mode != Mode::Val {
                if value.kind() != K::RefExpr
                    || value.child(K::Mut).is_some() != (mode == Mode::Mut)
                {
                    return Err(cx.mismatch(value));
                }
                let binding = record::local_binding(cx, one(value)?)?;
                let (root, local) = records.read(binding).ok_or_else(|| cx.mismatch(value))?;
                if mode == Mode::Mut && (root != binding || !local.allows(cx, binding, mode)) {
                    return Err(immutable_token_place(value));
                }
                root
            } else {
                let binding = record::local_binding(cx, value)?;
                records.owned(binding, value)?;
                binding
            };
            reserve_record(&mut reserved, root, mode, value)?;
            selected.insert(parameter.position, root);
        }
        if let Some(substitution) = substituted {
            let mut omitted = header
                .record_needs
                .iter()
                .filter(|parameter| explicit[parameter.position].is_none())
                .collect::<Vec<_>>();
            omitted.sort_by_key(|parameter| parameter.position);
            for parameter in omitted {
                let mode = parameter.layout.mode;
                let expected =
                    substitution.ty(parameter.layout.permission().expect("checked requirement"));
                let root = records
                    .select(cx, bound, &expected, mode, loans, &reserved)
                    .ok_or_else(|| {
                        Box::new(Diagnostic::new(
                            codes::PERMISSION_NOT_IN_SCOPE,
                            "no live record matches this call's required permission",
                            call.span(),
                            "this call needs an available record of the declared type and mode",
                        ))
                    })?;
                reserved.insert(root, mode);
                selected.insert(parameter.position, root);
            }
        }
        for parameter in &header.record_needs {
            let root = selected[&parameter.position];
            let (_, local) = records.read(root).ok_or_else(|| cx.mismatch(call))?;
            let (argument, fields) =
                local.arguments(root, cx.parameters.len(), parameter.layout.mode);
            record_arguments.push(argument);
            record_fields.extend(fields);
        }
    }
    for (value, param) in explicit.iter().copied().zip(declared_needs) {
        if param.kind != ContractInput::Proof {
            continue;
        }
        let domain = proverb_core::token_call_argument_type(
            calls.program,
            &calls.scope,
            declaration,
            TokenCallInputs {
                types: &ordinary,
                indices: &indices,
                logical: &logical,
                record_fields: &record_fields,
                depth: cx.parameters.len() - calls.witness_depth,
            },
        )
        .map_err(|_| cx.mismatch(call))?;
        let proof =
            if let Some(value) = value {
                cx.logical_value(value, &domain, value)?
            } else {
                cx.proof(&domain).ok_or_else(|| {
                    Box::new(Diagnostic::new(
                codes::PROOF_NOT_FOUND,
                "cannot prove this resource call's requirement",
                call.span(),
                "the omitted proof is required by the callee",
            )
            .help("establish the proposition before the call or pass its proof explicitly"))
                })?
            };
        logical.push(proof);
    }
    if explicit_tokens.iter().any(Option::is_none) {
        let expected = proverb_core::token_call_needs(
            calls.program,
            &calls.scope,
            declaration,
            TokenCallInputs {
                types: &ordinary,
                indices: &indices,
                logical: &logical,
                record_fields: &record_fields,
                depth: cx.parameters.len() - calls.witness_depth,
            },
            contract_start..contract_start + explicit_tokens.len(),
        )
        .map_err(|_| cx.mismatch(call))?;
        let mut selected = Vec::with_capacity(explicit_tokens.len());
        for (offset, ((_, mode), ty)) in token_needs().zip(&expected).enumerate() {
            let token = match explicit_tokens[offset].take() {
                Some(token) => token,
                None => select_token_input(
                    cx,
                    call,
                    bound,
                    tokens
                        .iter()
                        .chain(explicit_tokens.iter().flatten())
                        .chain(&selected),
                    ty,
                    mode,
                )?,
            };
            selected.push(token);
        }
        tokens.splice(contract_start..contract_start, selected);
    } else {
        tokens.splice(
            contract_start..contract_start,
            explicit_tokens.into_iter().flatten(),
        );
    }
    tokens.extend(record_arguments);
    let token_gives = header.token_give_count();
    let proof_gives = header.proof_give_count();
    let bind_tokens = token_gives != 0
        || header.record_result.is_some()
        || calls.track_token_types
            && matches!(
                destination,
                Destination::Bind(_)
                    | Destination::Runtime {
                        pattern: Some(_),
                        ..
                    }
                    | Destination::Runtime { tail: Some(_), .. }
            )
            && !signature.gives.is_empty();
    let (mut result_types, record_outputs) =
        if !bind_tokens && signature.results.is_empty() && signature.record_gives.is_empty() {
            (
                TokenCallResults {
                    logical: vec![],
                    tokens: vec![],
                },
                vec![],
            )
        } else {
            proverb_core::token_call_results(
                calls.program,
                &calls.scope,
                declaration,
                TokenCallInputs {
                    types: &ordinary,
                    indices: &indices,
                    logical: &logical,
                    record_fields: &record_fields,
                    depth: cx.parameters.len() - calls.witness_depth,
                },
                bind_tokens,
                &header.record_output_shapes,
            )
            .map_err(|_| cx.mismatch(call))?
        };
    let mut result_record = None;
    let contract_results = result_types
        .tokens
        .split_off(result_types.tokens.len() - token_gives);
    let contract_proofs = result_types
        .logical
        .split_off(result_types.logical.len() - proof_gives);
    let BoundOutputs {
        names: mut results,
        logical: logical_results,
        tokens: token_results,
    } = if let Some(record) = &header.record_result {
        // Core puts all logical values before the tokens, with the record's
        // fields after the explicit results in each group.
        let record_types = TokenCallResults {
            logical: result_types.logical.split_off(record.logical_prefix),
            tokens: result_types.tokens.split_off(record.token_prefix),
        };
        let logical_count = record_types.logical.len();
        let BoundOutputs {
            mut names,
            logical,
            tokens,
        } = bind_outputs(
            cx,
            call,
            bound,
            &destination,
            &header.outputs,
            result_types,
            logical_count + proof_gives,
        )?;
        let binding = match &destination {
            Destination::Bind(pattern)
            | Destination::Runtime {
                pattern: Some(pattern),
                ..
            } => {
                let slot = if pattern.kind() == K::TuplePat {
                    children(*pattern)[record.position]
                } else {
                    *pattern
                };
                crate::pattern_binding(cx.resolved, cx.file, slot)
                    .ok_or_else(|| unsupported(slot, "this token record result binding"))?
                    .index()
            }
            Destination::Runtime {
                tail: Some(tail), ..
            } => *tail,
            Destination::Return(_) => expression.index(),
            _ => {
                return Err(unsupported(
                    call,
                    "a token record result without an owned local binding",
                ));
            }
        };
        let (mut record_names, local) = record.layout.result(
            cx,
            binding,
            record_types,
            proof_gives,
            &declaration.parameters,
            &ordinary,
        );
        let record_tokens = record_names.split_off(logical_count);
        names.splice(record.logical_prefix..record.logical_prefix, record_names);
        names.extend(record_tokens);
        result_record = Some((binding, local));
        BoundOutputs {
            names,
            logical: logical
                .into_iter()
                .map(|term| traits::shifted(&term, logical_count as u32, 0))
                .collect(),
            tokens,
        }
    } else {
        bind_outputs(
            cx,
            call,
            bound,
            &destination,
            &header.outputs,
            result_types,
            proof_gives,
        )?
    };
    let bindings = if let Some(named) = contract_binds.and_then(|binds| binds.child(K::NamedPerms))
    {
        let labels = header
            .contract_gives
            .iter()
            .map(|entry| entry.label.as_deref())
            .collect::<Vec<_>>();
        crate::permissions::contract_labels(named, cx.text, &labels)?
            .into_iter()
            .map(|entry| {
                entry.and_then(|entry| {
                    entry
                        .children()
                        .filter(|part| part.kind() == K::Ident)
                        .nth(1)
                })
            })
            .collect()
    } else {
        let bindings: Vec<_> = contract_binds
            .into_iter()
            .flat_map(|binds| binds.children())
            .filter(|binding| matches!(binding.kind(), K::Ident | K::Underscore))
            .map(|binding| (binding.kind() == K::Ident).then_some(binding))
            .collect();
        if contract_binds.is_some() && bindings.len() != header.contract_gives.len() {
            return Err(unsupported(call, "this contract result binding list"));
        }
        bindings
    };
    let depth = cx.parameters.len() + proof_gives;
    let mut proof_names = Vec::with_capacity(proof_gives);
    let mut proof_types = contract_proofs.into_iter();
    let mut token_types = contract_results.into_iter();
    let mut record_bindings = Vec::new();
    for (i, output) in header.contract_gives.iter().enumerate() {
        let binding = bindings.get(i).copied().flatten();
        let name = binding.map_or_else(
            || format!("$unnamed resource contract result {} {i}", call.index()),
            |binding| format!("$resource contract result {}", binding.index()),
        );
        if output.kind == ContractOutput::Proof {
            cx.parameters.push((
                binding.map_or(u32::MAX, |name| name.index()),
                proof_types.next().expect("a checked contract proof result"),
            ));
            proof_names.push(name);
            continue;
        }
        if output.kind == ContractOutput::Record {
            record_bindings.push(binding.map(|name| name.index()));
            continue;
        }
        let token = BoundToken {
            name: name.clone(),
            ty: Some(token_types.next().expect("a checked contract token result")),
            depth,
        };
        if let Some(binding) = binding {
            bound.insert(binding.index(), token);
        } else {
            bound.unnamed.push(token);
        }
        results.push(name);
    }
    if proof_gives != 0 {
        let after_fields = signature.results.len() - proof_gives;
        results.splice(after_fields..after_fields, proof_names);
    }
    let result_substitution = (!signature.record_result_indices.is_empty()).then(|| Substitution {
        types: declaration
            .parameters
            .iter()
            .map(|parameter| parameter.name.clone())
            .zip(ordinary.iter().cloned())
            .collect(),
        indices: signature
            .index_inputs
            .iter()
            .cloned()
            .zip(indices.iter().cloned())
            .chain(
                signature
                    .record_result_indices
                    .iter()
                    .map(|(name, position)| {
                        (
                            name.clone(),
                            proverb_core::Term::Var(results[*position].clone()),
                        )
                    }),
            )
            .collect(),
    });
    let before_records = cx.parameters.len();
    for (index, ((layout, mut result), binding)) in header
        .record_output_layouts
        .iter()
        .zip(record_outputs)
        .zip(record_bindings)
        .enumerate()
    {
        let Some((records, _)) = &mut record_ports else {
            return Err(unsupported(call, "a whole record output in this call"));
        };
        if let Some(substitution) = &result_substitution {
            result.permission = substitution.ty(&signature.record_gives[index]);
        }
        let record = records.bind_output(cx, call, binding, layout, result)?;
        let name = record::name(record);
        if binding.is_none() {
            bound.unnamed_records.insert(name.clone());
        }
        results.push(name);
    }
    let record_fields = cx.parameters.len() - before_records;
    let instance =
        member.or_else(|| generic.then(|| CallTarget::Function(name.clone(), ordinary, indices)));
    logical.drain(..signature.index_inputs.len());
    let operation = if let Destination::Runtime {
        place, arguments, ..
    } = destination
    {
        if callee.resource_step {
            return Err(unsupported(call, "this runtime token call target"));
        }
        match instance {
            Some(target) => {
                TokenStep::RuntimeCallInstance(place, target, arguments, logical, tokens, results)
            }
            None => TokenStep::RuntimeCall(place, name, arguments, logical, tokens, results),
        }
    } else if let Some(target) = instance {
        TokenStep::CallInstance(target, logical, tokens, results)
    } else {
        TokenStep::Call(name, logical, tokens, results)
    };
    let statement = Stmt::TokenStep(Box::new(operation));
    let statement = if transfer.steps.is_empty() && result_record.is_none() {
        statement
    } else {
        transfer.steps.push(statement);
        if let Some((binding, local)) = result_record {
            let (records, _) = record_ports
                .as_mut()
                .expect("a record call has record storage");
            transfer.steps.extend(local.store(binding, depth));
            records.insert(binding, std::rc::Rc::new(local));
        }
        Stmt::Block(transfer.steps)
    };
    bound.field_arguments.clear();
    Ok(ResourceCall {
        statement,
        logical: logical_results
            .into_iter()
            .map(|term| traits::shifted(&term, (proof_gives + record_fields) as u32, 0))
            .collect(),
        tokens: token_results,
    })
}

struct Header {
    declaration: GenericFnDecl,
    explicit_needs: Vec<ContractNeed>,
    contract_gives: Vec<ContractGive>,
    outputs: Vec<Output>,
    tokens: Bindings,
    parameters: Vec<(u32, Term)>,
    witness_parameters: Vec<(Receiver, proverb_resolve::ItemId, usize)>,
    runtime_models: Vec<(Receiver, usize)>,
    model_values: BTreeMap<u32, Receiver>,
    shared_record_values: BTreeMap<u32, SharedRecordValues>,
    witness_depth: usize,
    record_parameters: Vec<record::Parameter>,
    record_needs: Vec<record::Parameter>,
    record_result: Option<RecordResult>,
    record_output_shapes: Vec<TokenCallResults>,
    record_output_layouts: Vec<record::LocalRecord>,
}

impl Header {
    fn token_give_count(&self) -> usize {
        self.contract_gives
            .iter()
            .filter(|entry| entry.kind == ContractOutput::Token)
            .count()
    }

    fn proof_give_count(&self) -> usize {
        self.contract_gives
            .iter()
            .filter(|entry| entry.kind == ContractOutput::Proof)
            .count()
    }
}

struct ContractGive {
    label: Option<String>,
    kind: ContractOutput,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ContractOutput {
    Proof,
    Token,
    Record,
}

struct ContractNeed {
    label: Option<String>,
    kind: ContractInput,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ContractInput {
    Proof,
    Token(Mode),
    Record,
}

impl ContractNeed {
    fn token_mode(&self) -> Option<Mode> {
        match self.kind {
            ContractInput::Proof | ContractInput::Record => None,
            ContractInput::Token(mode) => Some(mode),
        }
    }
}

struct RecordResult {
    position: usize,
    layout: record::LocalRecord,
    logical_prefix: usize,
    token_prefix: usize,
}

fn bind_signature_witnesses(
    cx: &mut Context<'_>,
    f: &FnSig,
    decl: Node<'_>,
) -> Result<Vec<proverb_core::TraitApplication>> {
    let types = crate::lower::Types {
        sigs: &cx.checked.sigs,
        names: cx.names,
        local: None,
        parameters: &f.generics,
        never_type_used: &cx.names.never_type_used,
    };
    // Core binds all model types before any witnesses.
    for parameter in f.generics.iter().filter(|p| p.kind == GenericKind::Type) {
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
    Ok(bounds)
}

fn bind_runtime_witnesses(
    cx: &mut Context<'_>,
    program: &Program,
    scope: &Scope,
    signature: &FnSig,
    decl: Node<'_>,
) -> Result<()> {
    let bounds = bind_signature_witnesses(cx, signature, decl)?;
    let has_witness = |bound: &&proverb_core::TraitApplication| {
        program
            .generics
            .traits
            .iter()
            .any(|tr| tr.name == bound.name && tr.logical_interface.is_some())
    };
    let mut seen = std::collections::HashSet::new();
    if scope.parameters != crate::generic_parameters(&signature.generics)
        || !scope
            .bounds
            .iter()
            .filter(has_witness)
            .filter(|bound| seen.insert(*bound))
            .eq(bounds.iter().filter(has_witness))
    {
        return Err(unsupported(
            decl,
            "a runtime method's resource witness order",
        ));
    }
    Ok(())
}

/// The receiver-kind rule permits a concrete permission implementation to
/// use a ledger contract even though pure implementations use proof terms.
pub(crate) fn concrete_fungible_law(resolved: &Resolved, checked: &Checked, f: &FnSig) -> bool {
    f.resource_step
        && f.name == "same"
        && f.owner.is_some_and(|owner| {
            matches!(checked.sigs.impls[owner.0 as usize].interface,
                Some((Def::Item(id), _)) if resolved.world.is_std_item(id, "perm", "Fungible"))
        })
}

fn call_signature(resolved: &Resolved, checked: &Checked, id: FnId) -> FnId {
    if concrete_fungible_law(resolved, checked, &checked.sigs.fns[id.0 as usize]) {
        id
    } else {
        runtime::declared_member(checked, id).unwrap_or(id)
    }
}

pub(crate) fn member_owner(
    resolved: &Resolved,
    checked: &Checked,
    f: &FnSig,
) -> Option<(usize, bool, u32)> {
    if concrete_fungible_law(resolved, checked, f) {
        return None;
    }
    if let Some(owner) = f.trait_owner {
        return Some((
            1 + checked.sigs.traits[&owner].generics.len(),
            true,
            owner.0,
        ));
    }
    let owner = f.owner?;
    let implementation = &checked.sigs.impls[owner.0 as usize];
    implementation.interface.as_ref()?;
    Some((implementation.generics.len(), false, owner.0))
}

pub(crate) fn erased_declaration(name: String) -> FnDecl {
    FnDecl {
        name,
        trusted: None,
        intrinsic: None,
        resource_step: true,
        token_contract: None,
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
    }
}

fn check_fungible_contract(
    cx: &mut Context<'_>,
    f: &FnSig,
    decl: Node<'_>,
    results: &[Term],
) -> Result<()> {
    runtime::check_source_structure(cx.resolved, cx.checked, cx.function_id())?;
    let mismatch = || {
        Box::new(
            Diagnostic::new(
                proverb_types::codes::MISMATCH,
                "the result does not match the Fungible law",
                decl.child(K::Ret).unwrap_or(decl).span(),
                "this must prove equality of both argument snapshots",
            )
            .help("use the declared result after renaming the two arguments"),
        )
    };
    let [left, right] = f.params.as_slice() else {
        return Err(mismatch());
    };
    let (_, receiver) = implementing_type(cx.resolved, cx.checked, f);
    let expected_indices = receiver
        .child(K::ValueArgs)
        .into_iter()
        .flat_map(children)
        .map(|arg| cx.expr(arg))
        .collect::<Result<Vec<_>>>()?;
    let snapshot = |cx: &mut Context<'_>, parameter: u32| {
        let view = cx.shared_record_values.get(&parameter).ok_or_else(|| {
            unsupported(
                decl,
                "a Fungible resource law without a checked permission snapshot",
            )
        })?;
        let (schema, item, depth) = (view.schema.clone(), view.item, view.depth);
        let indices = schema
            .stable_indices(cx.parameters.len())
            .collect::<Vec<_>>();
        if indices.len() != expected_indices.len()
            || indices
                .iter()
                .zip(&expected_indices)
                .any(|(actual, expected)| !exact_index(cx, decl, actual, expected))
        {
            return Err(Box::new(Diagnostic::new(
                proverb_types::codes::MISMATCH,
                "the parameter indices do not match Self",
                decl.child(K::Params).unwrap_or(decl).span(),
                "both borrows must use the implementing type's indices",
            )));
        }
        schema.snapshot(cx, decl, item, depth)
    };
    let a = snapshot(cx, left.decl)?;
    let b = snapshot(cx, right.decl)?;
    let ty = cx.infer(a.clone(), decl)?;
    let Term::Sort { level } = cx.infer(ty.clone(), decl)? else {
        return Err(mismatch());
    };
    if results != [apps(cu("Eq", vec![level]), [ty, a, b])] {
        return Err(mismatch());
    }
    Ok(())
}

fn header(
    cx: &mut Context<'_>,
    schemas: &record::Schemas,
    f: &FnSig,
    decl: Node<'_>,
) -> Result<Header> {
    let trusted = decl
        .child(K::TrustedNote)
        .filter(|_| {
            f.resource_step
                && f.owner.is_none()
                && f.trait_owner.is_none()
                && decl.child(K::Block).is_none()
                && cx
                    .resolved
                    .world
                    .in_std(cx.resolved.world.file(f.file).module)
        })
        .and_then(|note| note.child(K::Str))
        .and_then(|reason| proverb_syntax::lex::string_value(reason.text(cx.text)));
    let supported_owner = f.owner.is_none_or(|id| {
        let owner = &cx.checked.sigs.impls[id.0 as usize];
        (f.resource_step || owner.interface.is_some())
            && owner.generics.iter().all(|p| {
                p.kind == GenericKind::Type
                    || f.resource_step
                        && p.kind == GenericKind::Logical
                        && (owner.interface.is_none()
                            || ledger_generic(p)
                            || concrete_fungible_law(cx.resolved, cx.checked, f))
            })
    });
    let supported_receiver = f.receiver.is_none()
        || (!f.resource_step
            && f.written_receiver
                .or(f.self_ty)
                .is_some_and(|ty| runtime_parameter(cx.resolved, cx.checked, f, ty)));
    let has_record_contract = !f.record_needs.is_empty() || !f.record_gives.is_empty();
    let ledger_proofs = ledger_proof_requirements(cx.resolved, f, decl);
    let has_index_requirement =
        f.generics.iter().any(|p| p.opaque_index.is_some()) && !ledger_proofs.is_empty();
    if !supported_owner
        || !supported_receiver
        || mode(f.ret_mode) != Mode::Val
        || decl.child(K::Extern).is_some()
        || decl.child(K::Gives).is_some_and(|gives| {
            children(gives).into_iter().any(|item| {
                !token_need(cx.resolved, cx.file, item)
                    && item.child(K::ProofType).is_none()
                    && f.record_gives
                        .iter()
                        .all(|given| given.node != item.index())
            })
        })
        || decl.child(K::WhereClause).is_some()
        || decl.child(K::TrustedNote).is_some() && trusted.is_none()
        || f.generics.iter().any(|p| {
            p.kind == GenericKind::Const
                || p.kind == GenericKind::Logical
                    && !f.resource_step
                    && !contract_ledger_generic(f, p, has_index_requirement)
        })
    {
        return Err(unsupported(decl, "this signature of a token helper"));
    }
    let runtime = if f.resource_step {
        None
    } else {
        Some(runtime_result(cx.resolved, cx.checked, f)?)
    };
    let bounds = bind_signature_witnesses(cx, f, decl)?;
    let entry = cx.parameters.len();
    let owner = member_owner(cx.resolved, cx.checked, f);
    let index_inputs: Vec<String> = if let Some((outer, ..)) = owner {
        f.generics[..outer]
            .iter()
            .filter(|p| ledger_generic(p))
            .map(|p| p.name.clone())
            .collect()
    } else if has_record_contract || has_index_requirement {
        f.generics
            .iter()
            .filter(|p| p.kind == GenericKind::Logical)
            .map(|p| p.name.clone())
            .collect()
    } else if f.resource_step && bounds.iter().any(|bound| !bound.indices.is_empty()) {
        let logical: Vec<_> = f.generics.iter().filter(|p| ledger_generic(p)).collect();
        let last = logical.iter().rposition(|p| {
            bounds.iter().any(|bound| {
                bound
                    .indices
                    .iter()
                    .any(|term| matches!(term, proverb_core::Term::Var(name) if name == &p.name))
            })
        });
        logical[..last.map_or(0, |last| last + 1)]
            .iter()
            .map(|p| p.name.clone())
            .collect()
    } else {
        vec![]
    };
    if f.generics.iter().any(|p| p.kind == GenericKind::Logical) {
        let owner = f
            .trait_owner
            .map(|id| {
                let owner = &cx.checked.sigs.traits[&id];
                (owner.file, owner.node)
            })
            .or_else(|| {
                f.owner.map(|id| {
                    let owner = &cx.checked.sigs.impls[id.0 as usize];
                    (owner.file, owner.node)
                })
            })
            .and_then(|(file, node)| {
                cx.resolved
                    .world
                    .file(file)
                    .parsed
                    .tree
                    .node(node)
                    .child(K::Generics)
            });
        for generic in owner
            .into_iter()
            .chain(decl.child(K::Generics))
            .flat_map(children)
        {
            let token = generic
                .child(K::Ident)
                .ok_or_else(|| unsupported(generic, "this logical generic parameter"))?;
            if f.generics
                .iter()
                .any(|p| p.decl == token.index() && p.kind == GenericKind::Logical)
            {
                if generic.child(K::Eq).is_some() {
                    return Err(unsupported(
                        generic,
                        "a default on this logical value parameter",
                    ));
                }
                bind_logical_generic(cx, generic, token)?;
            }
        }
    }
    let mut pending = vec![];
    let mut pending_records = vec![];
    let mut bound = Bindings::new();
    for (position, (node, p)) in decl
        .child(K::Params)
        .into_iter()
        .flat_map(children)
        .filter(|node| node.kind() != K::SelfParam)
        .zip(&f.params)
        .enumerate()
    {
        let annotation = one(node)?;
        if token(cx.checked, p.ty) {
            let path = if annotation.kind() == K::RefType {
                one(annotation)?
            } else {
                annotation
            };
            pending.push((p.name.clone(), Some(p.decl), mode(p.mode), path));
        } else if record_item(cx.checked, cx.names, p.ty).is_some() {
            // Record fields are added together after explicit logical inputs.
            pending_records.push((position, p, annotation));
        } else if runtime.is_some() && runtime_parameter(cx.resolved, cx.checked, f, p.ty) {
            // Data ports are represented by the runtime place signature.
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
    let mut explicit_needs = Vec::new();
    let mut proof_needs = Vec::new();
    let mut pending_record_needs = Vec::new();
    for item in needs(decl) {
        let binding = item.child(K::Ident);
        if let Some(need) = f.record_needs.iter().find(|need| need.node == item.index()) {
            let mode = mode(need.mode);
            if owner.is_some() || item.child(K::If).is_some() {
                return Err(unsupported(
                    item,
                    "this mode or execution kind of a record requirement",
                ));
            }
            let annotation = path(item).ok_or_else(|| cx.mismatch(item))?;
            pending_record_needs.push((
                need.position,
                binding.map_or(item.index(), |name| name.index()),
                need.ty,
                annotation,
                mode,
            ));
            explicit_needs.push(ContractNeed {
                label: binding.map(|name| name.text(cx.text).to_owned()),
                kind: ContractInput::Record,
            });
            continue;
        }
        if let Some(proof) = item.child(K::ProofType) {
            if runtime.is_some() && !ledger_proofs.contains(&item.index()) {
                continue;
            }
            if item.child(K::If).is_some() {
                return Err(unsupported(
                    item,
                    "a conditional proof requirement of an erased step",
                ));
            }
            proof_needs.push((binding, proof));
            explicit_needs.push(ContractNeed {
                label: binding.map(|binding| binding.text(cx.text).to_owned()),
                kind: ContractInput::Proof,
            });
            continue;
        }
        let Some(path) = path(item).filter(|p| token_path(cx.resolved, cx.file, *p)) else {
            return Err(unsupported(item, "this requirement of a token helper"));
        };
        if item.child(K::If).is_some() {
            return Err(unsupported(item, "a conditional token requirement"));
        }
        let name = binding.map_or_else(
            || format!("$token need {}", item.index()),
            |binding| binding.text(cx.text).to_string(),
        );
        let mode = need_mode(item);
        explicit_needs.push(ContractNeed {
            label: binding.map(|_| name.clone()),
            kind: ContractInput::Token(mode),
        });
        pending.push((name, binding.map(|b| b.index()), mode, path));
    }
    let mut record_parameters = Vec::new();
    let shared_records = schemas.shared_ports
        && runtime.is_none()
        && f.owner.is_none()
        && f.trait_owner.is_none()
        && proof_needs.is_empty()
        && !pending_records.is_empty()
        && pending_records.iter().all(|(_, p, _)| {
            p.mode == proverb_types::Mode::Shr
                && record_item(cx.checked, cx.names, p.ty)
                    .is_some_and(|item| schemas.has_nominal_layout(cx, item))
        });
    let before_records = cx.parameters.len();
    for (position, p, annotation) in pending_records {
        if mode(p.mode) == Mode::Mut && runtime_parameter(cx.resolved, cx.checked, f, p.ty) {
            return Err(unsupported(
                annotation,
                "a mutable token record parameter with runtime fields",
            ));
        }
        let annotation = if annotation.kind() == K::RefType {
            one(annotation)?
        } else {
            annotation
        };
        let port = if shared_records || mode(p.mode) == Mode::Val {
            record::SignaturePort::PreferPacked
        } else {
            record::SignaturePort::Fields
        };
        let (layout, schema) = schemas.signature(cx, annotation, p.ty, mode(p.mode), port)?;
        if runtime.is_none()
            && layout.mode != Mode::Val
            && let Some(item) = record_item(cx.checked, cx.names, p.ty)
        {
            cx.shared_record_values
                .insert(p.decl, layout.shared_values(item, schema));
        }
        record_parameters.push(record::Parameter {
            position,
            binding: p.decl,
            layout: std::rc::Rc::new(layout),
        });
    }
    let before_record_needs = cx.parameters.len();
    let mut record_needs = Vec::new();
    // The checked call telescope groups shared, owned and exclusive fields.
    // Source positions are retained for contract argument selection.
    pending_record_needs.sort_by_key(|(_, _, _, _, mode)| match mode {
        Mode::Shr => 0,
        Mode::Val => 1,
        Mode::Mut => 2,
    });
    for (position, binding, ty, annotation, mode) in pending_record_needs {
        let (layout, schema) = schemas.signature(
            cx,
            annotation,
            ty,
            mode,
            record::SignaturePort::Contract(&index_inputs),
        )?;
        let permission = layout.permission().ok_or_else(|| {
            unsupported(
                annotation,
                "a record requirement without a checked nominal type and live indices",
            )
        })?;
        let item = record_item(cx.checked, cx.names, ty).ok_or_else(|| cx.mismatch(annotation))?;
        record_contract::require_fungible(cx, item, ty, permission, annotation)?;
        if mode != Mode::Val {
            cx.shared_record_values
                .insert(binding, layout.shared_values(item, schema));
        }
        record_needs.push(record::Parameter {
            position,
            binding,
            layout: std::rc::Rc::new(layout),
        });
    }
    // Proof requirements can read logical state from shared record
    // parameters, so their telescope follows those record fields.
    let before_proofs = cx.parameters.len();
    for (binding, proof) in proof_needs {
        let domain = cx.ty(proof)?;
        cx.parameters
            .push((binding.map_or(u32::MAX, |binding| binding.index()), domain));
    }
    let mut needs = pending
        .into_iter()
        .map(|(name, binding, mode, path)| {
            let ty = token_type(cx, path)?;
            let token = BoundToken {
                name: name.clone(),
                ty: Some(ty.clone()),
                depth: cx.parameters.len(),
            };
            if let Some(binding) = binding {
                bound.insert(binding, token);
            } else {
                bound.unnamed.push(token);
            }
            Ok(TokenParam { name, mode, ty })
        })
        .collect::<Result<Vec<_>>>()?;
    let input_depth = cx.parameters.len();
    needs.extend(
        record_parameters
            .iter()
            .filter(|parameter| parameter.layout.shared_permission().is_none())
            .flat_map(|p| record::ports(p, input_depth)),
    );
    let explicit_depth = if shared_records {
        before_records
    } else if !record_needs.is_empty() {
        before_record_needs
    } else {
        input_depth
    };
    let domains = cx.parameters[entry..explicit_depth]
        .iter()
        .map(|(_, ty)| ty.clone())
        .collect();
    let post_record_domains = if shared_records || !record_needs.is_empty() {
        cx.parameters[before_proofs..input_depth]
            .iter()
            .map(|(_, ty)| ty.clone())
            .collect()
    } else {
        vec![]
    };
    let mut results = vec![];
    let mut gives = vec![];
    let mut outputs = vec![];
    let mut record_result = None;
    let mut possible_result_indices = Vec::new();
    let result_base = cx.parameters.len();
    if runtime.map_or_else(|| !unit(cx.checked, f.ret), |shape| shape.count != 0) {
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
        let types = match cx.checked.sigs.interner.global_kind(f.ret) {
            Kind::Tuple(items) if parameters.len() != 1 => {
                cx.checked.sigs.interner.global_list(items)
            }
            _ => std::slice::from_ref(&f.ret),
        };
        if types.len() != parameters.len() {
            return Err(unsupported(result, "this token result signature"));
        }
        let mut record_port = None;
        for (index, ((ty, binding), &ty_id)) in parameters.into_iter().zip(types).enumerate() {
            if record_item(cx.checked, cx.names, ty_id).is_some() {
                if record_port.replace((index, ty_id, ty)).is_some() {
                    return Err(unsupported(ty, "an additional token record result"));
                }
                outputs.push(Output::Record);
            } else if runtime
                .and_then(|shape| shape.data)
                .is_some_and(|(data, _)| index == data)
            {
                outputs.push(Output::Runtime);
            } else if token_path(cx.resolved, cx.file, ty) || token(cx.checked, f.ret) {
                outputs.push(Output::Token);
                gives.push(token_type(cx, ty)?);
            } else {
                outputs.push(Output::Logical);
                let domain = cx.ty(ty)?;
                if let Some(binding) = binding {
                    cx.remember_model(binding.index(), Some(ty), None);
                    if !f.record_gives.is_empty() {
                        let name = format!("$record output index {}", binding.index());
                        cx.resource_index_sources
                            .insert(binding.index(), name.clone());
                        possible_result_indices.push((name, results.len()));
                    }
                }
                cx.parameters.push((
                    binding.map_or(u32::MAX, |name| name.index()),
                    domain.clone(),
                ));
                results.push(domain);
            }
        }
        // Core's token outputs are scoped over the full logical result
        // telescope, even when their source positions occur earlier.
        let mut remaining = results.len();
        let mut tokens = gives.iter_mut();
        for output in &outputs {
            match output {
                Output::Runtime | Output::Record => {}
                Output::Logical => remaining -= 1,
                Output::Token => {
                    let token = tokens.next().unwrap();
                    if remaining != 0 {
                        shift_token_indices(token, remaining);
                    }
                }
            }
        }
        if let Some((position, ty, annotation)) = record_port {
            let logical_prefix = results.len();
            let token_prefix = gives.len();
            let prefix_depth = cx.parameters.len();
            let (layout, _) = schemas.signature(
                cx,
                annotation,
                ty,
                Mode::Val,
                record::SignaturePort::PreferPacked,
            )?;
            let added = cx.parameters.len() - prefix_depth;
            results.extend(
                cx.parameters[prefix_depth..]
                    .iter()
                    .map(|(_, domain)| domain.clone()),
            );
            for ty in &mut gives {
                // Explicit tokens also live under the record's logical binders.
                shift_token_indices(ty, added);
            }
            gives.extend(layout.types(cx.parameters.len()).map(|(_, ty)| ty));
            record_result = Some(RecordResult {
                position,
                layout,
                logical_prefix,
                token_prefix,
            });
        }
    }
    let mut contract_gives = Vec::new();
    let mut given_tokens = Vec::new();
    let mut pending_record_outputs = Vec::new();
    let before_contract = results.len();
    for item in decl.child(K::Gives).into_iter().flat_map(children) {
        let binding = item.child(K::Ident);
        let label = binding.map(|name| name.text(cx.text).to_owned());
        if let Some(given) = f
            .record_gives
            .iter()
            .find(|given| given.node == item.index())
        {
            if owner.is_some()
                || given.mode != proverb_types::Mode::Val
                || item.child(K::If).is_some()
            {
                return Err(unsupported(item, "this record output contract"));
            }
            let annotation = path(item).ok_or_else(|| cx.mismatch(item))?;
            pending_record_outputs.push((given.ty, annotation));
            contract_gives.push(ContractGive {
                label,
                kind: ContractOutput::Record,
            });
        } else if let Some(proof) = item.child(K::ProofType) {
            if runtime.is_some() {
                continue;
            }
            if item.child(K::If).is_some() || need_mode(item) != Mode::Val {
                return Err(unsupported(item, "this proof result contract"));
            }
            let domain = cx.ty(proof)?;
            cx.parameters.push((
                binding.map_or(u32::MAX, |name| name.index()),
                domain.clone(),
            ));
            results.push(domain);
            contract_gives.push(ContractGive {
                label,
                kind: ContractOutput::Proof,
            });
        } else if let Some(ty) = path(item).filter(|ty| token_path(cx.resolved, cx.file, *ty)) {
            if item.child(K::If).is_some() || need_mode(item) != Mode::Val {
                return Err(unsupported(item, "this token result contract"));
            }
            given_tokens.push((token_type(cx, ty)?, results.len()));
            contract_gives.push(ContractGive {
                label,
                kind: ContractOutput::Token,
            });
        }
    }
    if results.len() != before_contract {
        for ty in &mut gives {
            shift_token_indices(ty, results.len() - before_contract);
        }
    }
    gives.extend(given_tokens.into_iter().map(|(mut ty, at)| {
        if at != results.len() {
            shift_token_indices(&mut ty, results.len() - at);
        }
        ty
    }));
    let mut record_gives = Vec::new();
    let mut record_output_shapes = Vec::new();
    let mut record_output_layouts = Vec::new();
    for (ty, annotation) in pending_record_outputs {
        let start = cx.parameters.len();
        let (layout, _) = schemas.signature(
            cx,
            annotation,
            ty,
            Mode::Val,
            record::SignaturePort::Contract(&index_inputs),
        )?;
        let permission = layout.permission().ok_or_else(|| {
            unsupported(
                annotation,
                "a record output without a checked nominal type and live indices",
            )
        })?;
        let item = record_item(cx.checked, cx.names, ty).ok_or_else(|| cx.mismatch(annotation))?;
        record_contract::require_fungible(cx, item, ty, permission, annotation)?;
        record_gives.push(permission.clone());
        record_output_shapes.push(TokenCallResults {
            logical: cx.parameters[start..]
                .iter()
                .map(|(_, ty)| ty.clone())
                .collect(),
            tokens: layout
                .types(cx.parameters.len())
                .map(|(_, ty)| ty)
                .collect(),
        });
        record_output_layouts.push(layout);
    }
    let record_result_indices = possible_result_indices
        .into_iter()
        .filter(|(name, _)| {
            record_gives.iter().any(|permission| match permission {
                Ty::Apply(_, _, indices) => indices
                    .iter()
                    .any(|term| matches!(term, proverb_core::Term::Var(index) if index == name)),
                _ => false,
            })
        })
        .collect();
    cx.parameters.truncate(result_base);
    if concrete_fungible_law(cx.resolved, cx.checked, f) {
        check_fungible_contract(cx, f, decl, &results)?;
    }
    let record_needs_for = |mode| {
        record_needs
            .iter()
            .filter(|parameter| parameter.layout.mode == mode)
            .map(|parameter| {
                (
                    record::name(parameter.binding),
                    parameter
                        .layout
                        .permission()
                        .expect("checked requirement")
                        .clone(),
                )
            })
            .collect()
    };
    let declaration = GenericFnDecl {
        parameters: crate::generic_parameters(&f.generics),
        bounds,
        equalities: vec![],
        logical: false,
        definition: FnDecl {
            trusted,
            resource_step: f.resource_step,
            lparams: index_inputs.clone(),
            token_contract: Some(TokenContract {
                domains,
                index_inputs,
                needs,
                shared_records: record_parameters
                    .iter()
                    .chain(&record_needs)
                    .filter_map(|parameter| {
                        Some((
                            record::name(parameter.binding),
                            parameter.layout.shared_permission()?.clone(),
                        ))
                    })
                    .collect(),
                owned_records: record_needs_for(Mode::Val),
                mutable_records: record_needs_for(Mode::Mut),
                post_record_domains,
                results,
                gives,
                record_gives,
                record_result_indices,
            }),
            ..erased_declaration(cx.names.fns[&cx.function_id()].clone())
        },
    };
    Ok(Header {
        declaration,
        explicit_needs,
        contract_gives,
        outputs,
        tokens: bound,
        parameters: std::mem::take(&mut cx.parameters),
        witness_parameters: std::mem::take(&mut cx.witness_parameters),
        runtime_models: std::mem::take(&mut cx.runtime_models),
        model_values: std::mem::take(&mut cx.model_values),
        shared_record_values: std::mem::take(&mut cx.shared_record_values),
        witness_depth: entry,
        record_parameters,
        record_needs,
        record_result,
        record_output_shapes,
        record_output_layouts,
    })
}

struct StatementSite<'a> {
    kind: Option<&'a RuntimeTokenSite>,
    records: &'a mut record::Records,
    loans: &'a mut record::Loans,
}

fn statement(
    cx: &mut Context<'_>,
    calls: &Calls<'_>,
    tokens: &mut Bindings,
    node: Node<'_>,
    inputs: Option<&ProofInputs<'_>>,
    mut site: Option<StatementSite<'_>>,
) -> Result<Stmt> {
    let (expr, destination) = match node.kind() {
        K::ExprStmt => (one(node)?, Destination::Discard),
        K::CallExpr | K::MethodCall | K::WithPerms => (node, Destination::Discard),
        K::LetStmt => {
            let parts: Vec<_> = children(node)
                .into_iter()
                .filter(|part| part.kind() != K::PermBinds)
                .collect();
            if let [pattern, initializer] | [pattern, _, initializer] = parts.as_slice()
                && initializer.kind() == K::StructExpr
                && let Some(site) = &mut site
            {
                let binding = crate::pattern_binding(cx.resolved, cx.file, *pattern)
                    .ok_or_else(|| unsupported(*pattern, "this token record initializer binding"))?
                    .index();
                let (code, record) = record::construct(cx, calls.schemas, tokens, node, binding)?;
                site.records.insert(binding, std::rc::Rc::new(record));
                return Ok(code);
            }
            if let [pattern, initializer] = parts.as_slice()
                && pattern.kind() == K::StructPat
                && initializer.kind() == K::PathExpr
                && let Some(site) = &site
            {
                let binding = record::local_binding(cx, *initializer)?;
                let record = site.records.owned(binding, *initializer)?;
                return record::destruct(cx, tokens, node, binding, record);
            }
            if let [pattern, initializer] | [pattern, _, initializer] = parts.as_slice()
                && pattern.kind() == K::IdentPat
                && initializer.kind() == K::PathExpr
            {
                let annotation = (parts.len() == 3).then(|| parts[1]);
                return transfer(cx, tokens, *pattern, *initializer, annotation);
            }
            let [pattern, initializer] = parts.as_slice() else {
                return Err(unsupported(node, "a token binding with a type annotation"));
            };
            (*initializer, Destination::Bind(*pattern))
        }
        _ => return Err(unsupported(node, "this statement in a token helper")),
    };
    let destination = match site.as_ref().and_then(|site| site.kind) {
        Some(RuntimeTokenSite::Call(place, arguments)) => Destination::Runtime {
            pattern: match destination {
                Destination::Bind(pattern) => Some(pattern),
                _ => None,
            },
            place: place.clone(),
            arguments: arguments.clone(),
            tail: matches!(node.kind(), K::CallExpr | K::MethodCall | K::WithPerms)
                .then(|| node.index()),
        },
        Some(_) => unreachable!("not a token call marker"),
        None => destination,
    };
    Ok(call(
        calls,
        cx,
        expr,
        tokens,
        SourceCall {
            destination,
            contract_binds: node.child(K::PermBinds),
            proof_inputs: inputs,
            record_ports: site.map(|site| (site.records, site.loans)),
        },
    )?
    .statement)
}

fn transfer(
    cx: &mut Context<'_>,
    tokens: &mut Bindings,
    pattern: Node<'_>,
    source: Node<'_>,
    annotation: Option<Node<'_>>,
) -> Result<Stmt> {
    use proverb_core::TokenIndex;

    let binding = crate::pattern_binding(cx.resolved, cx.file, pattern)
        .ok_or_else(|| unsupported(pattern, "this token result binding"))?;
    let destination = format!("$resource transfer {}", binding.index());
    let original = argument(cx, source, Mode::Val, tokens)?;
    let depth = cx.parameters.len();
    let mut binding_type = original.clone();
    binding_type.name = destination.clone();
    let indices = if let Some(annotation) = annotation {
        if !token_path(cx.resolved, cx.file, annotation) || original.ty.is_none() {
            return Err(cx.mismatch(annotation));
        }
        let expected = token_type(cx, annotation)?;
        let actual = original.type_at(depth);
        let proofs = prove_indices(cx, &actual, &expected, source, annotation)?;
        let location = TokenIndex {
            value: expected.location.clone(),
            equality: proofs.location,
        };
        let contribution = TokenIndex {
            value: expected.contribution.clone(),
            equality: proofs.contribution,
        };
        binding_type.ty = Some(expected);
        binding_type.depth = depth;
        Some(Box::new((location, contribution)))
    } else {
        None
    };
    let from = original.name.clone();
    tokens.insert(binding.index(), binding_type);
    Ok(Stmt::TokenStep(Box::new(TokenStep::Transfer(
        from,
        indices,
        destination,
    ))))
}

fn prove_indices(
    cx: &mut Context<'_>,
    actual: &TokenType,
    expected: &TokenType,
    source: Node<'_>,
    annotation: Node<'_>,
) -> Result<proverb_core::TokenEquality> {
    if actual.carrier != expected.carrier {
        return Err(cx.mismatch(annotation));
    }
    let proof = |cx: &mut Context<'_>, old: &Term, value: &Term, label| {
        if old == value {
            return Ok(None);
        }
        let domain = cx.infer(old.clone(), source)?;
        let reflexivity = apps(cu("Eq.refl", vec![1]), [domain.clone(), old.clone()]);
        let goal = apps(cu("Eq", vec![1]), [domain, old.clone(), value.clone()]);
        // Core checks this same reflexivity proof when an index has no explicit evidence.
        if cx.check(reflexivity, goal.clone()) {
            return Ok(None);
        }
        cx.proof(&goal).map(Some).ok_or_else(|| {
            Box::new(
                Diagnostic::new(
                    codes::PROOF_NOT_FOUND,
                    format!("cannot prove the token {label} required here"),
                    annotation.span(),
                    format!(
                        "the {label} of `{}` must equal the declared {label}",
                        source.text(cx.text)
                    ),
                )
                .help(format!("supply an equality proof for the token's {label}")),
            )
        })
    };
    Ok(proverb_core::TokenEquality {
        location: proof(cx, &actual.location, &expected.location, "location")?,
        contribution: proof(
            cx,
            &actual.contribution,
            &expected.contribution,
            "contribution",
        )?,
    })
}

fn prove_index_equality(cx: &mut Context<'_>, at: Node<'_>, goal: &Term) -> Result<Term> {
    cx.proof(goal).ok_or_else(|| {
        Box::new(
            Diagnostic::new(
                codes::PROOF_NOT_FOUND,
                "cannot prove the permission index required here",
                at.span(),
                "this permission's index must equal the declared index",
            )
            .help("supply a proof that the two logical indices are equal"),
        )
    })
}

fn returned_parts<'a>(cx: &Context<'_>, value: Node<'a>, count: usize) -> Result<Vec<Node<'a>>> {
    let values = if count == 1 {
        vec![value]
    } else if value.kind() == K::TupleExpr {
        children(value)
    } else {
        return Err(unsupported(value, "this resource result expression"));
    };
    if values.len() != count {
        return Err(cx.mismatch(value));
    }
    Ok(values)
}

fn returned_values(
    cx: &mut Context<'_>,
    header: &Header,
    bound: &Bindings,
    value: Node<'_>,
    entry: usize,
) -> Result<(Vec<Term>, Vec<String>)> {
    let values = returned_parts(cx, value, header.outputs.len())?;
    let signature = header
        .declaration
        .definition
        .token_contract
        .as_ref()
        .unwrap();
    let mut logical = Vec::with_capacity(signature.results.len());
    let mut tokens = Vec::with_capacity(signature.gives.len());
    let mut images = Vec::new();
    if !signature.results.is_empty() {
        images.extend((0..entry).rev().map(|index| Term::Bound {
            index: (index + cx.parameters.len() - entry) as u32,
        }));
    }
    for (value, kind) in values.into_iter().zip(&header.outputs) {
        match kind {
            Output::Logical => {
                let domain = proverb_core::typed_postcondition::join::substitute(
                    &images,
                    &signature.results[logical.len()],
                )
                .map_err(|_| cx.mismatch(value))?;
                let term = cx.logical_value(value, &domain, value)?;
                images.push(term.clone());
                logical.push(term);
            }
            Output::Token => tokens.push(argument(cx, value, Mode::Val, bound)?.name.clone()),
            Output::Runtime | Output::Record => {}
        }
    }
    Ok((logical, tokens))
}

fn prove_contract_outputs(
    cx: &mut Context<'_>,
    header: &Header,
    at: Node<'_>,
    entry: usize,
    logical: &mut Vec<Term>,
) -> Result<()> {
    let proofs = header.proof_give_count();
    if proofs == 0 {
        return Ok(());
    }
    let signature = header
        .declaration
        .definition
        .token_contract
        .as_ref()
        .unwrap();
    let start = signature.results.len() - proofs;
    if start != logical.len() {
        return Err(cx.mismatch(at));
    }
    let depth = cx.parameters.len();
    let mut images = (0..entry)
        .map(|slot| Term::Bound {
            index: (depth - 1 - slot) as u32,
        })
        .chain(logical.iter().cloned())
        .collect::<Vec<_>>();
    for domain in &signature.results[start..] {
        let goal = proverb_core::typed_postcondition::join::substitute(&images, domain)
            .map_err(|_| cx.mismatch(at))?;
        let proof = cx.proof(&goal).ok_or_else(|| {
            Box::new(Diagnostic::new(
                codes::PROOF_NOT_FOUND,
                "cannot prove this resource step's result contract",
                at.span(),
                "the proved result is required on this return",
            ))
        })?;
        images.push(proof.clone());
        logical.push(proof);
    }
    Ok(())
}

fn erased_logical_statement(cx: &Context<'_>, statement: Node<'_>) -> bool {
    let mut expression = match statement.kind() {
        K::RewriteStmt => return true,
        K::ExprStmt => one(statement).ok(),
        K::LetStmt
            if statement.child(K::IdentPat).is_some()
                && statement.child(K::PermBinds).is_none() =>
        {
            statement.children().filter(|part| !part.is_token()).last()
        }
        _ => None,
    };
    while let Some(paren) = expression.filter(|expression| expression.kind() == K::ParenExpr) {
        expression = one(paren).ok();
    }
    let Some(expression) = expression else {
        return false;
    };
    match expression.kind() {
        K::ProveExpr | K::SnapExpr | K::ModelExpr | K::UnfoldExpr => true,
        K::StructExpr => expression
            .child(K::PathExpr)
            .and_then(|path| cx.traits.receiver(cx, path).ok())
            .is_some_and(|receiver| cx.opaque_struct(&receiver).is_some()),
        K::CallExpr => cx.checked.bodies[cx.function_id().0 as usize]
            .as_ref()
            .and_then(|body| body.calls.get(&expression.index()))
            .is_some_and(|target| {
                let signature = &cx.checked.sigs.fns[target.function.0 as usize];
                signature.logic && !signature.resource_step
            }),
        _ => false,
    }
}

fn body(
    cx: &mut Context<'_>,
    decl: Node<'_>,
    mut calls: Calls<'_>,
    header: &Header,
    mut bound: Bindings,
) -> Result<Stmt> {
    let entry = cx.parameters.len();
    let body = decl
        .child(K::Block)
        .ok_or_else(|| unsupported(decl, "a token helper without a checked body"))?;
    if header.token_give_count() != 0
        || !header.record_output_layouts.is_empty()
        || has_implicit_token_call(cx, &calls, body)
    {
        bound.start_tracking(Some(header));
        calls.track_token_types = true;
    }
    let mut steps = vec![];
    let mut records = record::Records::default();
    for parameter in &header.record_parameters {
        if parameter.layout.mode == Mode::Val {
            let storage = parameter
                .layout
                .store(parameter.binding, cx.parameters.len());
            for statement in &storage {
                bound.track(&calls, None, statement);
            }
            steps.extend(storage);
        }
        records.insert(parameter.binding, parameter.layout.clone());
    }
    for parameter in &header.record_needs {
        records.insert(parameter.binding, parameter.layout.clone());
    }
    steps.extend(erased_block(
        cx, body, &calls, header, bound, records, entry,
    )?);
    Ok(Stmt::Block(steps))
}

fn has_implicit_token_call(cx: &Context<'_>, calls: &Calls<'_>, node: Node<'_>) -> bool {
    implicit_token_call(cx, calls, node)
        || node.kind() != K::WithPerms
            && node
                .children()
                .filter(|child| !child.is_token())
                .any(|child| has_implicit_token_call(cx, calls, child))
}

fn erased_conditional(
    cx: &mut Context<'_>,
    conditional: Node<'_>,
    calls: &Calls<'_>,
    header: &Header,
    bound: Bindings,
    records: record::Records,
    entry: usize,
) -> Result<Stmt> {
    let nodes = children(conditional);
    let [condition, yes, no] = nodes.as_slice() else {
        return Err(unsupported(
            conditional,
            "an erased resource conditional without two arms",
        ));
    };
    let condition_value = cx.expr(*condition)?;
    if !cx.check(condition_value.clone(), c("Bool")) {
        return Err(unsupported(
            *condition,
            "a resource condition that is not Boolean",
        ));
    }
    let depth = cx.parameters.len();
    let locals = cx.local_values.clone();
    let rewrites = cx.rewrites.len();
    let equations = cx.join_rewrites.len();
    let models = cx.model_values.clone();
    let snapshots = cx.snapshot_values.clone();
    let mut arm = |node, tag, bound, records| {
        let selected = c(tag);
        let guard = apps(
            cu("Eq", vec![1]),
            [c("Bool"), condition_value.clone(), selected.clone()],
        );
        cx.parameters.push((u32::MAX, guard));
        cx.join_rewrites.push(opening::Rewrite {
            left: traits::shifted(&condition_value, 1, 0),
            right: selected,
            ty: c("Bool"),
            equation: Term::Bound { index: 0 },
            level: 1,
            parameters: cx.parameters.len(),
        });
        let result = erased_block(cx, node, calls, header, bound, records, entry);
        cx.parameters.truncate(depth);
        cx.local_values.clone_from(&locals);
        cx.rewrites.truncate(rewrites);
        cx.join_rewrites.truncate(equations);
        cx.model_values.clone_from(&models);
        cx.snapshot_values.clone_from(&snapshots);
        result.map(Stmt::Block)
    };
    let yes = arm(*yes, "Bool.true", bound.clone(), records.clone())?;
    let no = arm(*no, "Bool.false", bound, records)?;
    Ok(Stmt::LogicalIf(
        condition_value,
        Box::new(yes),
        Box::new(no),
    ))
}

fn erased_block(
    cx: &mut Context<'_>,
    body: Node<'_>,
    calls: &Calls<'_>,
    header: &Header,
    mut bound: Bindings,
    mut records: record::Records,
    entry: usize,
) -> Result<Vec<Stmt>> {
    if body.kind() == K::IfExpr {
        return Ok(vec![erased_conditional(
            cx, body, calls, header, bound, records, entry,
        )?]);
    }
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
    let mut tail = tail;
    while let Some(value) = tail.filter(|value| value.kind() == K::ParenExpr) {
        tail = Some(one(value)?);
    }
    let mut steps = vec![];
    for node in statements {
        if erased_logical_statement(cx, *node) {
            let (ty, value) = cx.logical_statement(*node)?;
            // An unused local still has a checked type. Keep it in the
            // ordinary proof-kernel term without adding a ledger assumption.
            let evidence = sequence::checked_let(ty, value, c("True.intro"));
            let predicate = cx.parameters[..calls.witness_depth]
                .iter()
                .rev()
                .fold(c("True"), |body, (_, ty)| lam(ty.clone(), body));
            steps.push(Stmt::TokenStep(Box::new(TokenStep::ExportProof(
                format!("$erased logical check {}", node.index()),
                evidence,
                TokenProof::Closed(predicate),
            ))));
            continue;
        }
        let mut loans = record::Loans::default();
        let statement = statement(
            cx,
            calls,
            &mut bound,
            *node,
            None,
            Some(StatementSite {
                kind: None,
                records: &mut records,
                loans: &mut loans,
            }),
        )?;
        bound.track(calls, None, &statement);
        loans.append(&mut steps, statement);
    }
    if let Some(condition) = tail.filter(|value| value.kind() == K::IfExpr) {
        steps.push(erased_conditional(
            cx, condition, calls, header, bound, records, entry,
        )?);
        return Ok(steps);
    }
    if header.outputs.is_empty() {
        if let Some(value) = tail
            && (value.kind() != K::TupleExpr || !children(value).is_empty())
        {
            let mut loans = record::Loans::default();
            let result = call(
                calls,
                cx,
                value,
                &mut bound,
                SourceCall {
                    destination: Destination::Discard,
                    contract_binds: None,
                    proof_inputs: None,
                    record_ports: Some((&mut records, &mut loans)),
                },
            )?;
            bound.track(calls, None, &result.statement);
            loans.append(&mut steps, result.statement);
        }
        let mut names = vec![];
        let mut logical = vec![];
        let result = tail.unwrap_or(body);
        prove_contract_outputs(cx, header, result, entry, &mut logical)?;
        bound.append_contract_outputs(cx, result, header, entry, &logical, &mut names)?;
        records.append_outputs(cx, result, header, &bound, &logical, &mut names)?;
        if logical.is_empty() {
            steps.push(Stmt::Ret(Operand::Unit, names));
        } else {
            steps.push(Stmt::TokenStep(Box::new(TokenStep::Return(logical, names))));
        }
        return Ok(steps);
    }
    let value = tail.ok_or_else(|| unsupported(body, "a resource result without a value"))?;
    let plain_call = direct_call(value);
    let resource_call = plain_call
        .and_then(|call| {
            cx.checked.bodies[cx.function_id().0 as usize]
                .as_ref()?
                .calls
                .get(&call.index())
        })
        .is_some_and(|call| {
            calls.headers.contains_key(&call.function.0)
                || Primitive::of(
                    cx.resolved,
                    cx.checked,
                    &cx.checked.sigs.fns[call.function.0 as usize],
                )
                .is_some()
        });
    let (mut logical, mut tokens) = if resource_call {
        let mut loans = record::Loans::default();
        let output = call(
            calls,
            cx,
            value,
            &mut bound,
            SourceCall {
                destination: Destination::Return(&header.outputs),
                contract_binds: None,
                proof_inputs: None,
                record_ports: Some((&mut records, &mut loans)),
            },
        )?;
        bound.track(calls, None, &output.statement);
        loans.append(&mut steps, output.statement);
        (output.logical, output.tokens)
    } else {
        returned_values(cx, header, &bound, value, entry)?
    };
    if header.record_result.is_some() {
        let mut transferred =
            record::return_transfer(cx, header, &records, value, logical, tokens)?;
        steps.append(&mut transferred.steps);
        logical = transferred.logical;
        tokens = transferred.tokens;
    }
    prove_contract_outputs(cx, header, value, entry, &mut logical)?;
    bound.append_contract_outputs(cx, value, header, entry, &logical, &mut tokens)?;
    records.append_outputs(cx, value, header, &bound, &logical, &mut tokens)?;
    steps.push(Stmt::TokenStep(Box::new(TokenStep::Return(
        logical, tokens,
    ))));
    Ok(steps)
}

fn share_record_ports(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    prepared: &BTreeSet<u32>,
) -> bool {
    let nominal = |ty| {
        record_item(checked, names, ty).is_some_and(|id| record::Schemas::nominal_item(names, id))
    };
    let borrows_nominal = |f: &FnSig| {
        f.params
            .iter()
            .any(|p| mode(p.mode) != Mode::Val && nominal(p.ty))
    };

    // A grouped port must get its whole record from every caller. A shared
    // formal from a field-wise signature cannot be repacked as a nominal
    // record. A prepared proof body also retains its field-wise calls.
    names.token_steps.iter().all(|&id| {
        let f = &checked.sigs.fns[id as usize];
        if !borrows_nominal(f) {
            return true;
        }
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        f.resource_step
            && f.owner.is_none()
            && f.trait_owner.is_none()
            && !needs(decl)
                .into_iter()
                .any(|item| item.child(K::ProofType).is_some())
            && f.params
                .iter()
                .filter(|p| record_item(checked, names, p.ty).is_some())
                .all(|p| mode(p.mode) == Mode::Shr && nominal(p.ty))
    }) && prepared.iter().all(|&id| {
        checked.bodies[id as usize].as_ref().is_none_or(|body| {
            body.calls
                .values()
                .all(|call| !borrows_nominal(&checked.sigs.fns[call.function.0 as usize]))
        })
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn elaborate(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    traits: &Traits,
    mut environment: CheckedLogicEnv,
    runtime_sites: &[(FnId, Vec<ResourceSite>)],
    prepared_exports: &BTreeSet<u32>,
    program: &mut Program,
    diags: &mut Vec<(FileId, Diagnostic)>,
) {
    let ordinary = program.fns.len();
    let generic = program.generics.functions.len();
    let start = diags.len();
    let mut headers = BTreeMap::new();
    let schemas = record::Schemas::for_bodies(share_record_ports(
        resolved,
        checked,
        names,
        prepared_exports,
    ));
    for id in names.token_steps.iter().copied().map(FnId) {
        let f = &checked.sigs.fns[id.0 as usize];
        if Primitive::of(resolved, checked, f).is_some() {
            continue;
        }
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        let mut cx = Context::new(resolved, checked, names, traits, id, None, environment);
        let result = header(&mut cx, &schemas, f, decl);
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
    let mut owners = BTreeMap::new();
    let mut members = BTreeMap::new();
    for (&id, header) in &headers {
        let f = &checked.sigs.fns[id as usize];
        if member_owner(resolved, checked, f).is_some() {
            let id = FnId(id);
            let Some(target) = runtime::Target::find(checked, names, program, id) else {
                diags.push((
                    f.file,
                    codes::core_rejected(f.name_span, "resource member lost its declaration"),
                ));
                continue;
            };
            target.definition_mut(program).token_contract =
                header.declaration.definition.token_contract.clone();
            owners.insert(target.source_declaration(), id);
            members.insert(id.0, target);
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
        if !f.resource_step {
            continue;
        }
        if header.declaration.definition.trusted.is_some() {
            bodies.push((id, None));
            continue;
        }
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        if f.trait_owner.is_some() && decl.child(K::Block).is_none() {
            continue;
        }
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
        cx.shared_record_values = std::mem::take(&mut header.shared_record_values);
        let tokens = std::mem::take(&mut header.tokens);
        let header = &headers[&id];
        // A relay's signature carries its token types across calls. Within a
        // body, only primitives that inspect inputs need intermediate types.
        let typed_binding = decl
            .child(K::Block)
            .into_iter()
            .flat_map(children)
            .any(|node| {
                node.kind() == K::LetStmt
                    && node
                        .child(K::PathType)
                        .is_some_and(|path| token_path(resolved, f.file, path))
            });
        let track_token_types = typed_binding
            || checked.bodies[id as usize].as_ref().is_some_and(|body| {
                body.calls.values().any(|call| {
                    Primitive::of(
                        resolved,
                        checked,
                        &checked.sigs.fns[call.function.0 as usize],
                    )
                    .is_some_and(Primitive::reads_token)
                })
            });
        let scope = members.get(&id).map_or_else(
            || member_scope(&Scope::default(), &header.declaration),
            |target| target.scope(program),
        );
        let calls = Calls {
            program,
            headers: &headers,
            schemas: &schemas,
            scope,
            witness_depth: header.witness_depth,
            track_token_types,
        };
        let result = body(&mut cx, decl, calls, header, tokens);
        environment = cx.environment;
        match result {
            Ok(body) => bodies.push((id, Some(body))),
            Err(error) => diags.push((f.file, *error)),
        }
    }
    if diags.len() != start {
        return;
    }
    for (id, sites) in runtime_sites {
        let f = &checked.sigs.fns[id.0 as usize];
        let tree = &resolved.world.file(f.file).parsed.tree;
        let decl = tree.node(f.node);
        let Some(target) = runtime::Target::find(checked, names, program, *id) else {
            diags.push((
                f.file,
                codes::core_rejected(decl.span(), "token call lost its function"),
            ));
            continue;
        };
        owners.insert(target.source_declaration(), *id);
        let entry = headers.get(&id.0);
        if let Some(entry) = entry {
            target.definition_mut(program).token_contract =
                entry.declaration.definition.token_contract.clone();
        }
        if prepared_exports.contains(&id.0)
            || (f.trait_owner.is_some() && decl.child(K::Block).is_none())
        {
            continue;
        }
        let Some(mut core_body) = target.definition_mut(program).body.take() else {
            diags.push((
                f.file,
                codes::core_rejected(decl.span(), "token call lost its function body"),
            ));
            continue;
        };
        let mut cx = Context::new(resolved, checked, names, traits, *id, None, environment);
        let lowered = (|| {
            let scope = target.scope(program);
            // The logical terms below must use the exact model and evidence
            // order that the ledger will assign to this emitted declaration.
            bind_runtime_witnesses(&mut cx, program, &scope, f, decl)?;
            let calls = Calls {
                program,
                headers: &headers,
                schemas: &schemas,
                scope,
                witness_depth: cx.parameters.len(),
                track_token_types: true,
            };
            runtime_body::lower(
                &mut cx,
                &calls,
                tree,
                sites,
                &mut core_body,
                &ProofBridges::default(),
                entry,
            )
        })();
        environment = cx.environment;
        match lowered {
            Ok(_) => target.definition_mut(program).body = Some(core_body),
            Err(error) => {
                diags.push((f.file, *error));
            }
        }
    }
    for (id, body) in bodies {
        if let Some(target) = members.get(&id) {
            target.definition_mut(program).body = body;
            continue;
        }
        let mut f = headers.remove(&id).unwrap().declaration;
        f.definition.body = body;
        let target =
            if f.parameters.is_empty() && f.bounds.is_empty() && f.definition.lparams.is_empty() {
                let index = program.fns.len();
                program.fns.push(f.definition);
                runtime::Target::Function(index)
            } else {
                let index = program.generics.functions.len();
                program.generics.functions.push(f);
                runtime::Target::Generic(index)
            };
        owners.insert(target.source_declaration(), FnId(id));
    }
    schemas.attach_layouts(program, names);
    if diags.len() == start
        && let Err(error) = proverb_core::check_source_token_steps(
            &mut environment,
            program,
            !runtime_sites.is_empty(),
        )
    {
        let id = error
            .declaration
            .and_then(|d| owners.get(&d).copied())
            .unwrap_or_else(|| {
                names
                    .token_steps
                    .iter()
                    .copied()
                    .map(FnId)
                    .find(|id| {
                        error
                            .message
                            .split_once(": ")
                            .is_some_and(|(name, _)| name == names.fns[id])
                    })
                    .unwrap_or_else(|| FnId(*names.token_steps.first().unwrap()))
            });
        let error = error.message;
        let f = &checked.sigs.fns[id.0 as usize];
        let moved = error.contains("live token") || error.contains("live resource token");
        let (headline, hint) = if error.contains("a linear token record must be consumed") {
            (
                "this function leaves a linear permission unconsumed",
                "transfer, return or take apart the permission on every path that leaves its scope",
            )
        } else if error.contains("overlapping token arguments")
            || error.contains("overlapping loan")
        {
            (
                "this call passes the same token to overlapping arguments",
                "use separate tokens when one of the arguments moves or exclusively borrows a token",
            )
        } else if !f.resource_step && moved {
            (
                "this function uses a token after transferring it",
                "borrow the token if the later use still needs it",
            )
        } else if !f.resource_step
            && (error.contains("unknown token record")
                || error.contains("unpack needs a packed token record"))
        {
            (
                "this function uses an unavailable token record",
                "use the destination binding after moving the record",
            )
        } else if !f.resource_step && error.contains("paths disagree on live primitive tokens") {
            (
                "paths that merge must agree on which resource tokens are still held",
                "borrow the token, or transfer it on every path that reaches the join",
            )
        } else if !f.resource_step && error.contains("loop backedge changes live primitive tokens")
        {
            (
                "a path to the next loop iteration transfers an incoming resource token",
                "borrow the token if the next iteration still needs it",
            )
        } else if !f.resource_step {
            (
                "this function cannot satisfy a token call",
                "check the argument types, token locations and contribution indices",
            )
        } else if error.contains("cyclic erased resource steps") {
            (
                "these erased resource calls form a cycle",
                "remove the cycle between the resource helpers",
            )
        } else if error.contains("a borrowed token") {
            (
                "this helper consumes a token it only borrowed",
                "borrow the token at the call or require an owned input",
            )
        } else if moved {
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
                if f.resource_step {
                    "in this resource helper"
                } else {
                    "in this runtime function"
                },
            )
            .help(hint),
        ));
    }
    if diags.len() != start {
        program.fns.truncate(ordinary);
        program.generics.functions.truncate(generic);
    }
}
