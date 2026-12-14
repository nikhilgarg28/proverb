//! Typed elaboration of pure logical definitions. Candidate proof terms are
//! checked here for source diagnostics and checked independently on core
//! admission. File interfaces are sealed dependent bundles.
use crate::{Names, codes};
use proverb_core::proof_kernel::{CheckedLogicEnv, Definition, Term, unfold};
use proverb_resolve::{Def, FileId, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Node};
use proverb_types::{Checked, FnId};
use std::collections::{BTreeMap, BTreeSet};
pub(crate) mod charter;
mod conditional;
mod constructors;
mod control_sequence;
mod equality;
mod kept;
mod matching;
mod model_values;
mod opaque;
mod opening;
mod proof_exports;
mod propositions;
mod quantification;
pub(crate) mod runtime;
mod search;
mod sequence;
mod snapshots;
mod totality;
mod traits;
pub(crate) use opaque::{AssetRepresentation, OpaqueType, opaque_definitions};
pub(crate) use traits::pure_record;
use traits::{Receiver, Traits};

type Result<T> = std::result::Result<T, Box<Diagnostic>>;
fn logical_name(name: &str) -> String {
    format!("$source logical {name}")
}
fn c(name: &str) -> Term {
    cu(name, vec![])
}

/// A copyable, opaque logical struct with one supported field has the field's
/// representation inside its checked type definition. Clients see a distinct
/// opaque type, with construction and projection guarded by field visibility.
pub(crate) fn opaque_type(
    resolved: &Resolved,
    sigs: &proverb_types::Sigs,
    adt: &proverb_types::AdtSig,
) -> Option<OpaqueType> {
    let [field] = adt.fields.as_slice() else {
        return None;
    };
    let field_type = field.ty;
    let asset_family = resolved.world.is_std_item(adt.item, "perm", "Asset")
        && adt.generics.len() == 1
        && adt.generics[0].kind == proverb_types::GenericKind::Type
        && matches!(adt.bounds.as_slice(), [bound]
            if resolved.world.is_std_item(bound.interface, "perm", "Charter")
                && sigs.interner.global_kind(bound.receiver) == proverb_types::Kind::Param(0)
                && bound.arguments.is_empty());
    if !adt.logical
        || !adt.copy
        || adt.not_discard
        || !adt.generics.is_empty() && !asset_family
        || adt.foreign
        || adt.kind != proverb_types::AdtKind::Struct
        || field.vis != proverb_resolve::Vis::File
    {
        return None;
    }
    let item = resolved.world.item(adt.item);
    let source = resolved.world.file(item.file);
    let decl = source.parsed.tree.node(item.node);
    if decl.child(K::WhereClause).is_some() || decl.child(K::Params).is_some() {
        return None;
    }
    let builtin = |file, path: Node<'_>| {
        if path.child(K::ValueArgs).is_some()
            || path.children().any(|n| n.child(K::GenericArgs).is_some())
        {
            return None;
        }
        let token = path
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .last()?
            .child(K::Ident)?;
        let Def::Builtin(i) = resolved_at(resolved, file, token.index())? else {
            return None;
        };
        Some(proverb_resolve::names::BUILTIN[i as usize].0)
    };
    // an open struct's classes are written in its spec
    let (class_file, class_node) = resolved.world.attributed(adt.item);
    for bound in resolved
        .world
        .file(class_file)
        .parsed
        .tree
        .node(class_node)
        .child(K::Bounds)?
        .children()
        .filter(|n| n.kind() == K::Bound)
    {
        if !matches!(
            builtin(class_file, bound.child(K::PathType)?)?,
            "Logical" | "Copy"
        ) || bound.child(K::Bang).is_some()
            || bound.child(K::Question).is_some()
        {
            return None;
        }
    }
    let fields = children(decl.child(K::FieldList)?);
    let [field] = fields.as_slice() else {
        return None;
    };
    let source_type = field.child(K::PathType)?;
    let name = format!("$source opaque type {}", adt.item.0);
    let representation = match builtin(item.file, source_type) {
        Some("Nat") => c("Nat"),
        Some("Int") => c("Int"),
        _ if !asset_family => {
            let proverb_types::Kind::Adt(asset, arguments) = sigs.interner.global_kind(field_type)
            else {
                return None;
            };
            if !resolved.world.is_std_item(asset, "perm", "Asset") {
                return None;
            }
            let [carrier] = sigs.interner.global_list(arguments) else {
                return None;
            };
            return Some(OpaqueType::Asset(AssetRepresentation {
                name,
                declaration: adt.item,
                asset,
                carrier: *carrier,
                source_type: source_type.index(),
            }));
        }
        _ => return None,
    };
    let universe = Term::Sort { level: 1 };
    let (r#type, value) = if asset_family {
        // The erased carrier remains opaque. Charter arguments distinguish
        // asset types even though their private representation is shared.
        (
            pi(universe.clone(), universe.clone()),
            lam(universe, representation),
        )
    } else {
        (universe, representation)
    };
    Some(OpaqueType::Ready(Definition {
        name,
        r#type,
        value,
        opaque_body: true,
    }))
}
fn cu(name: &str, levels: Vec<u32>) -> Term {
    Term::Constant {
        name: name.into(),
        levels,
    }
}
fn app(f: Term, a: Term) -> Term {
    Term::App {
        r#fn: Box::new(f),
        arg: Box::new(a),
    }
}
fn apps(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(f, app)
}
fn lam(domain: Term, body: Term) -> Term {
    Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn pi(domain: Term, body: Term) -> Term {
    Term::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn unsupported(n: Node<'_>, what: &str) -> Box<Diagnostic> {
    Box::new(codes::not_yet(n.span(), "written here", what))
}
fn children(n: Node<'_>) -> Vec<Node<'_>> {
    n.children().filter(|n| !n.is_token()).collect()
}
fn one(n: Node<'_>) -> Result<Node<'_>> {
    let nodes = children(n);
    if nodes.len() == 1 {
        Ok(nodes[0])
    } else {
        Err(unsupported(n, "this logical expression"))
    }
}
pub(super) fn resolved_at(resolved: &Resolved, file: FileId, token: u32) -> Option<Def> {
    let uses = &resolved.files[file.0 as usize].uses;
    uses.binary_search_by_key(&token, |u| u.at)
        .ok()
        .map(|i| uses[i].def)
}

/// Recognize a capture by its declaration, including through import aliases.
pub(super) fn capture_builtin(
    resolved: &Resolved,
    file: FileId,
    target: Node<'_>,
) -> Option<&'static str> {
    if target.kind() != K::PathExpr {
        return None;
    }
    let segment = target
        .children()
        .filter(|n| n.kind() == K::PathSeg)
        .last()?;
    let Def::Builtin(id) = resolved_at(resolved, file, segment.child(K::Ident)?.index())? else {
        return None;
    };
    let name = proverb_resolve::names::BUILTIN[id as usize].0;
    matches!(name, "final").then_some(name)
}

/// Bang forms have their own syntax identity; ordinary calls may resolve
/// to the legacy built-in declarations, including through an import alias.
pub(super) fn capture_form(
    resolved: &Resolved,
    file: FileId,
    expression: Node<'_>,
) -> Option<&'static str> {
    match expression.kind() {
        K::ModelExpr => Some("model"),
        K::FinalExpr => Some("final"),
        K::CallExpr => {
            let target = expression
                .children()
                .find(|n| !n.is_token() && n.kind() != K::Args)?;
            capture_builtin(resolved, file, target)
        }
        _ => None,
    }
}

/// Both spellings use the final-model binder supplied only by a mutable guarantee.
pub(super) fn final_operand(expression: Node<'_>) -> Result<Node<'_>> {
    if expression.kind() == K::FinalExpr {
        return one(expression);
    }
    let arguments = expression.child(K::Args).map(children).unwrap_or_default();
    match arguments.as_slice() {
        [argument] => Ok(*argument),
        _ => Err(unsupported(
            expression,
            "final without exactly one mutable parameter",
        )),
    }
}

pub(super) fn model_argument(capture: Node<'_>) -> Result<Node<'_>> {
    let mut arg = one(capture)?;
    while arg.kind() == K::ParenExpr {
        arg = one(arg)?;
    }
    Ok(arg)
}

fn names_logical_local(resolved: &Resolved, file: FileId, place: Node<'_>) -> bool {
    use proverb_resolve::LocalKind::{Field, Held, Let, Param, Result, SelfValue};
    place.kind() == K::PathExpr
        && place
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .last()
            .and_then(|segment| {
                segment
                    .children()
                    .find(|n| matches!(n.kind(), K::Ident | K::SelfLower))
            })
            .is_some_and(|token| {
                matches!(resolved_at(resolved, file, token.index()), Some(Def::Local(local))
                    if matches!(local.kind, Let | Param | Field | Held | Result | SelfValue))
            })
}

fn logical_local_place(resolved: &Resolved, file: FileId, place: Node<'_>) -> bool {
    match place.kind() {
        K::FieldExpr | K::ParenExpr => {
            one(place).is_ok_and(|base| logical_local_place(resolved, file, base))
        }
        _ => names_logical_local(resolved, file, place),
    }
}

pub(super) fn model_place(resolved: &Resolved, file: FileId, place: Node<'_>) -> Result<()> {
    if names_logical_local(resolved, file, place) {
        return Ok(());
    }
    match place.kind() {
        K::FieldExpr | K::ParenExpr => model_place(resolved, file, one(place)?),
        K::FinalExpr | K::CallExpr if capture_form(resolved, file, place) == Some("final") => {
            Ok(())
        }
        K::PrefixExpr if place.child(K::Star).is_some() => {
            Err(unsupported(place, "a dereference in a model capture"))
        }
        K::IndexExpr | K::CallExpr | K::MethodCall => Err(unsupported(
            place,
            "this projected place in a model capture",
        )),
        _ => Err(Box::new(
            Diagnostic::new(
                proverb_types::codes::NOT_A_PLACE,
                "`model` reads a place",
                place.span(),
                "this is not a place",
            )
            .help("bind the value first, then capture the binding"),
        )),
    }
}

fn logical_carrier(resolved: &Resolved, file: FileId, parameter: &proverb_types::Generic) -> bool {
    parameter.bound_nodes.iter().any(|node| {
        let bound = resolved.world.file(file).parsed.tree.node(*node);
        let Some(token) = bound
            .child(K::PathType)
            .and_then(|p| p.children().filter(|n| n.kind() == K::PathSeg).last())
            .and_then(|s| s.child(K::Ident))
        else {
            return false;
        };
        match resolved_at(resolved, file, token.index()) {
            Some(Def::Planned(i)) => proverb_resolve::names::PLANNED[i as usize].0 == "Logical",
            Some(Def::Builtin(i)) => proverb_resolve::names::BUILTIN[i as usize].0 == "Logical",
            _ => false,
        }
    })
}

/// Runtime type parameters enter pure logic through their declared model
/// uses. The type itself does not become a Copy logical value.
fn parameter_model(
    resolved: &Resolved,
    checked: &Checked,
    file: FileId,
    decl: Node<'_>,
    parameter: u32,
) -> bool {
    fn mentions(resolved: &Resolved, file: FileId, node: Node<'_>, parameter: u32) -> bool {
        if node.is_token() {
            return matches!(resolved_at(resolved,file,node.index()),Some(Def::Local(local)) if local.decl == parameter);
        }
        node.children()
            .any(|n| mentions(resolved, file, n, parameter))
    }
    fn scan(
        resolved: &Resolved,
        checked: &Checked,
        file: FileId,
        node: Node<'_>,
        parameter: u32,
        seen: &mut std::collections::BTreeSet<(u32, u32, u32)>,
    ) -> bool {
        if matches!(node.kind(), K::PathType | K::PathExpr)
            && let Some(segment) = node.children().filter(|n| n.kind() == K::PathSeg).last()
            && let Some(token) = segment.child(K::Ident)
            && let Some(arguments) = segment.child(K::GenericArgs)
        {
            let def = resolved_at(resolved, file, token.index());
            if matches!(def,Some(Def::Planned(i)) if proverb_resolve::names::PLANNED[i as usize].0 == "ModelOf")
                && mentions(resolved, file, arguments, parameter)
            {
                return true;
            }
            if let Some(Def::Item(item)) = def
                && let Some(id) = checked.sigs.fn_of_item.get(&item)
            {
                let callee = &checked.sigs.fns[id.0 as usize];
                for (formal, actual) in callee.generics.iter().zip(children(arguments)) {
                    if callee.logic
                        && mentions(resolved, file, actual, parameter)
                        && seen.insert((callee.file.0, callee.node, formal.decl))
                        && scan(
                            resolved,
                            checked,
                            callee.file,
                            resolved
                                .world
                                .file(callee.file)
                                .parsed
                                .tree
                                .node(callee.node),
                            formal.decl,
                            seen,
                        )
                    {
                        return true;
                    }
                }
            }
        }
        node.children()
            .filter(|n| !n.is_token())
            .any(|n| scan(resolved, checked, file, n, parameter, seen))
    }
    scan(
        resolved,
        checked,
        file,
        decl,
        parameter,
        &mut std::collections::BTreeSet::from([(file.0, decl.index(), parameter)]),
    )
}

/// Source statements that may belong to an erased entry proof prefix. Every
/// selected statement is still checked by postcondition elaboration before the
/// core program is returned; this predicate alone never certifies a proof.
pub(super) fn entry_proof_statement(n: Node<'_>) -> bool {
    if n.kind() == K::RewriteStmt {
        return true;
    }
    if n.kind() == K::LetStmt && n.child(K::ProofType).is_some() {
        return true;
    }
    if matches!(n.kind(), K::LetStmt | K::ExprStmt) {
        fn proof_expression(n: Node<'_>) -> bool {
            matches!(n.kind(), K::UnfoldExpr | K::ProveExpr)
                || (matches!(n.kind(), K::ParenExpr | K::IfExpr)
                    && children(n).into_iter().any(proof_expression))
                || (n.kind() == K::Block
                    && children(n).last().is_some_and(|tail| {
                        tail.kind() == K::ExprStmt
                            && tail.child(K::Semi).is_none()
                            && children(*tail).into_iter().any(proof_expression)
                    }))
        }
        return children(n).into_iter().any(proof_expression);
    }
    false
}

fn logical_call_statement(
    resolved: &Resolved,
    checked: &Checked,
    body: Option<&proverb_types::Body>,
    file: FileId,
    n: Node<'_>,
) -> bool {
    if !matches!(n.kind(), K::LetStmt | K::ExprStmt) {
        return false;
    }
    fn logical_call(
        resolved: &Resolved,
        checked: &Checked,
        body: Option<&proverb_types::Body>,
        file: FileId,
        n: Node<'_>,
    ) -> bool {
        if n.kind() == K::ParenExpr {
            return children(n)
                .into_iter()
                .any(|n| logical_call(resolved, checked, body, file, n));
        }
        if n.kind() == K::Block {
            return children(n).last().is_some_and(|tail| {
                tail.kind() == K::ExprStmt
                    && tail.child(K::Semi).is_none()
                    && children(*tail)
                        .into_iter()
                        .any(|n| logical_call(resolved, checked, body, file, n))
            });
        }
        if !matches!(n.kind(), K::CallExpr | K::MethodCall) {
            return false;
        }
        if let Some(call) = body.and_then(|b| b.calls.get(&n.index())) {
            let target = &checked.sigs.fns[call.function.0 as usize];
            return target.logic && !target.permission_step;
        }
        let Some(target) = children(n).into_iter().find(|n| n.kind() != K::Args) else {
            return false;
        };
        let Some(token) = target
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .last()
            .and_then(|n| n.child(K::Ident))
        else {
            return false;
        };
        let def = resolved_at(resolved, file, token.index());
        let id = match def {
            Some(Def::Item(item)) => checked.sigs.fn_of_item.get(&item),
            Some(Def::Local(local)) => checked.sigs.local_fns.get(&(file, local.decl)),
            _ => None,
        };
        id.is_some_and(|id| {
            let target = &checked.sigs.fns[id.0 as usize];
            target.logic && !target.permission_step
        }) || equality::helper_name(def).is_some()
    }
    children(n)
        .into_iter()
        .any(|n| logical_call(resolved, checked, body, file, n))
}

fn snapshot_binding(statement: Node<'_>) -> bool {
    fn snapshot(mut expression: Node<'_>) -> bool {
        while expression.kind() == K::ParenExpr {
            let Ok(inner) = one(expression) else {
                return false;
            };
            expression = inner;
        }
        expression.kind() == K::SnapExpr
    }
    statement.kind() == K::LetStmt && children(statement).last().is_some_and(|&n| snapshot(n))
}

pub(super) fn runtime_proof_statement(
    resolved: &Resolved,
    checked: &Checked,
    body: Option<&proverb_types::Body>,
    file: FileId,
    n: Node<'_>,
) -> bool {
    entry_proof_statement(n)
        || logical_call_statement(resolved, checked, body, file, n)
        || kept::assignment(resolved, file, n).is_some()
        || snapshot_binding(n)
}

pub(super) fn proof_assignment_value<'a>(
    resolved: &Resolved,
    file: FileId,
    statement: Node<'a>,
) -> Option<Node<'a>> {
    kept::assignment(resolved, file, statement)?;
    let mut expression = children(statement).into_iter().next()?;
    while expression.kind() == K::ParenExpr {
        expression = children(expression).into_iter().next()?;
    }
    children(expression).into_iter().nth(1)
}

#[derive(Clone)]
struct SharedRecordValues {
    item: proverb_resolve::ItemId,
    depth: usize,
    fields: Vec<(String, Term)>,
    schema: std::rc::Rc<charter::RecordSchema>,
}

struct Context<'a> {
    traits: &'a Traits,
    current: Option<FnId>,
    record: Option<proverb_resolve::ItemId>,
    recursive_proposition: Option<(proverb_resolve::ItemId, usize)>,
    self_impl: Option<usize>,
    witness_parameters: Vec<(Receiver, proverb_resolve::ItemId, usize)>,
    member_parameters: Vec<(proverb_resolve::ItemId, usize, usize)>,
    self_snapshot_parameter: Option<usize>,
    runtime_models: Vec<(Receiver, usize)>,
    resolved: &'a Resolved,
    checked: &'a Checked,
    names: &'a Names,
    file: FileId,
    text: &'a str,
    // Each type is written in the scope preceding that parameter.
    parameters: Vec<(u32, Term)>,
    environment: CheckedLogicEnv,
    rewrites: Vec<opening::Rewrite>,
    /// Immutable logical let values, scoped at the parameter depth where they
    /// were checked. Substitution preserves ordinary let reduction during
    /// proof search instead of turning a known value into an arbitrary input.
    local_values: Vec<(u32, Term, usize)>,
    /// Static source receiver provenance, keyed by declaration token. Retaining
    /// it across scopes does not retain a value or a fact: expr still checks the
    /// live binding and every projection checks its actual kernel model.
    model_values: BTreeMap<u32, Receiver>,
    /// Only erased, shared formals are represented here. The permission
    /// fields stay in the token ledger and have no pure term.
    shared_record_values: BTreeMap<u32, SharedRecordValues>,
    /// Snapshot projections use the declaration's snapshot field types.
    snapshot_values: BTreeMap<u32, Receiver>,
    snapshot_bindings: std::collections::BTreeSet<u32>,
    charter_snapshots: Vec<(u32, usize)>,
    charter_proof_sources: BTreeMap<String, u32>,
    charter_index_sources: BTreeMap<u32, String>,
    runtime_values: BTreeMap<u32, sequence::RuntimeValue>,
    /// Mutable formals' result-model binders, present only while checking gives.
    final_parameters: Vec<(u32, usize)>,
    visible_facts: Option<(usize, Vec<Term>)>,
    join_conditions: Option<(usize, Vec<Term>)>,
    /// Checked compiler equations, separate from ordered source rewrites.
    join_rewrites: Vec<opening::Rewrite>,
}
impl<'a> Context<'a> {
    fn new(
        resolved: &'a Resolved,
        checked: &'a Checked,
        names: &'a Names,
        traits: &'a Traits,
        current: FnId,
        self_impl: Option<usize>,
        environment: CheckedLogicEnv,
    ) -> Self {
        let file = checked.sigs.fns[current.0 as usize].file;
        let mut cx = Self::at_file(resolved, checked, names, traits, file, environment);
        cx.current = Some(current);
        cx.self_impl = self_impl;
        cx
    }
    fn at_file(
        resolved: &'a Resolved,
        checked: &'a Checked,
        names: &'a Names,
        traits: &'a Traits,
        file: FileId,
        environment: CheckedLogicEnv,
    ) -> Self {
        Self {
            resolved,
            checked,
            names,
            traits,
            current: None,
            record: None,
            recursive_proposition: None,
            self_impl: None,
            file,
            text: &resolved.world.file(file).text,
            parameters: vec![],
            witness_parameters: vec![],
            member_parameters: vec![],
            self_snapshot_parameter: None,
            runtime_models: vec![],
            environment,
            rewrites: vec![],
            local_values: vec![],
            model_values: BTreeMap::new(),
            shared_record_values: BTreeMap::new(),
            snapshot_values: BTreeMap::new(),
            snapshot_bindings: std::collections::BTreeSet::new(),
            charter_snapshots: vec![],
            charter_proof_sources: BTreeMap::new(),
            charter_index_sources: BTreeMap::new(),
            runtime_values: BTreeMap::new(),
            final_parameters: vec![],
            visible_facts: None,
            join_conditions: None,
            join_rewrites: vec![],
        }
    }
    fn scope(&self) -> Option<&proverb_types::FnSig> {
        self.current.map(|id| &self.checked.sigs.fns[id.0 as usize])
    }

    fn shared_record(&self, place: Node<'_>) -> Option<&SharedRecordValues> {
        if self.shared_record_values.is_empty() || place.kind() != K::PathExpr {
            return None;
        }
        let name = one(place).ok()?.child(K::Ident)?;
        let Def::Local(local) = resolved_at(self.resolved, self.file, name.index())? else {
            return None;
        };
        self.shared_record_values.get(&local.decl)
    }
    fn generic_signature(
        &self,
    ) -> (
        &[proverb_types::Generic],
        &[proverb_types::items::TraitApplication],
    ) {
        if let Some(item) = self.record {
            let record = &self.checked.sigs.adts[&item];
            (&record.generics, &record.bounds)
        } else if let Some(function) = self.scope() {
            (&function.generics, &function.bounds)
        } else {
            (&[], &[])
        }
    }
    fn function_id(&self) -> FnId {
        self.current
            .expect("this operation belongs to a function task")
    }
    fn bind_model(&mut self, receiver: Receiver) {
        if !self.runtime_models.iter().any(|(r, _)| *r == receiver) {
            self.runtime_models.push((receiver, self.parameters.len()));
            self.parameters.push((u32::MAX, Term::Sort { level: 1 }));
        }
    }
    fn model(&self, receiver: &Receiver) -> Option<Term> {
        if let Some((_, position)) = self.runtime_models.iter().find(|(r, _)| r == receiver) {
            return Some(Term::Bound {
                index: (self.parameters.len() - 1 - position) as u32,
            });
        }
        let available = self
            .runtime_models
            .iter()
            .map(|(r, position)| {
                (
                    r.clone(),
                    Term::Bound {
                        index: (self.parameters.len() - 1 - position) as u32,
                    },
                )
            })
            .collect::<Vec<_>>();
        self.traits.model(receiver, &available)
    }

    fn bind_witness(
        &mut self,
        receiver: Receiver,
        tr: proverb_resolve::ItemId,
        at: Node<'_>,
    ) -> Result<()> {
        if self.resolved.world.is_std_item(tr, "perm", "Fungible")
            && !matches!(receiver, Receiver::Local(decl) if self.scope().is_some_and(|scope| {
                scope.generics.iter().any(|p| p.decl == decl && p.copy
                    && logical_carrier(self.resolved, scope.file, p))
            }))
        {
            return Err(unsupported(
                at,
                "a Fungible witness without known pure logical inputs",
            ));
        }
        let interface = &self.traits.interfaces[&tr];
        if interface.self_model && self.model(&receiver).is_none() {
            self.bind_model(receiver.clone());
        }
        let inputs = interface
            .inputs_at(self, &receiver)
            .ok_or_else(|| unsupported(at, "this logical bound's receiver snapshot or model"))?;
        let ty = interface.type_at(inputs);
        self.witness_parameters
            .push((receiver, tr, self.parameters.len()));
        self.parameters.push((u32::MAX, ty));
        Ok(())
    }

    fn bind_self_inputs(&mut self, interface: &traits::Interface) {
        if interface.self_model {
            self.bind_model(Receiver::SelfType);
        }
        if interface.self_snapshot {
            self.self_snapshot_parameter = Some(self.parameters.len());
            self.parameters.push((u32::MAX, Term::Sort { level: 1 }));
        }
    }

    fn bind_default_members(&mut self, tr: proverb_resolve::ItemId) {
        self.bind_self_inputs(&self.traits.interfaces[&tr]);
        let needed = self
            .traits
            .default_members(self.resolved, self.checked, self.function_id());
        for member in needed {
            let ty = self.member_type(tr, member);
            self.member_parameters
                .push((tr, member, self.parameters.len()));
            self.parameters.push((u32::MAX, ty));
        }
    }
    fn member_type(&self, tr: proverb_resolve::ItemId, member: usize) -> Term {
        let interface = &self.traits.interfaces[&tr];
        let arguments = interface
            .inputs_at(self, &Receiver::SelfType)
            .expect("bound trait receiver inputs");
        let members = interface.members_at(&arguments);
        let values = (0..member)
            .map(|m| {
                self.member_parameters
                    .iter()
                    .find(|(t, i, _)| *t == tr && *i == m)
                    .map(|(_, _, p)| Term::Bound {
                        index: (self.parameters.len() - 1 - p) as u32,
                    })
                    // A missing, unused prefix is replaced with a loose index.
                    // The default dependency closure ensures any used prefix is bound.
                    .unwrap_or(Term::Bound {
                        index: u32::MAX / 2,
                    })
            })
            .collect::<Vec<_>>();
        traits::instantiate(&members[member].ty, &values, 0)
    }
    fn close_from(&self, from: usize, mut expression: Term, lambda: bool) -> Term {
        for (_, ty) in self.parameters[from..].iter().rev() {
            expression = if lambda {
                lam(ty.clone(), expression)
            } else {
                pi(ty.clone(), expression)
            };
        }
        expression
    }
    fn close(&self, expression: Term, lambda: bool) -> Term {
        self.close_from(0, expression, lambda)
    }
    fn check(&mut self, expression: Term, expected: Term) -> bool {
        self.environment
            .check_in_context(
                self.parameters.iter().map(|(_, ty)| ty),
                &expression,
                &expected,
            )
            .is_ok()
    }
    fn infer(&mut self, expression: Term, at: Node<'_>) -> Result<Term> {
        let checked = self
            .environment
            .infer(self.close(expression, true))
            .map_err(|_| self.mismatch(at))?;
        let mut ty = checked.type_();
        for _ in &self.parameters {
            let Term::Pi { body, .. } = ty else {
                return Err(self.mismatch(at));
            };
            ty = body;
        }
        Ok(ty.clone())
    }
    fn mismatch(&self, at: Node<'_>) -> Box<Diagnostic> {
        Box::new(
            Diagnostic::new(
                proverb_types::codes::MISMATCH,
                "this logical expression does not have the required type",
                at.span(),
                "type does not match",
            )
            .note(format!("the expression is `{}`", at.text(self.text)))
            .help("check the logical parameter and result types of the values used here"),
        )
    }
    fn path(&mut self, n: Node<'_>) -> Result<Term> {
        let segments: Vec<_> = n.children().filter(|n| n.kind() == K::PathSeg).collect();
        if let Some(segment) = segments.last()
            && let Some(token) = segment.child(K::Ident)
            && let Some(Def::Item(item)) = resolved_at(self.resolved, self.file, token.index())
            && self.resolved.world.item(item).kind == proverb_resolve::ItemKind::Prop
        {
            if segments.iter().any(|s| {
                s.child(K::ValueArgs).is_some()
                    || s.index() != segment.index() && s.child(K::GenericArgs).is_some()
            }) {
                return Err(unsupported(n, "indexed arguments on this proposition path"));
            }
            return self.proposition_path(n, *segment, item);
        }
        if n.child(K::ValueArgs).is_some()
            || segments.iter().any(|s| s.child(K::ValueArgs).is_some())
        {
            return Err(unsupported(n, "this indexed logical call"));
        }
        if let [segment] = segments.as_slice()
            && let Some(token) = segment.child(K::Ident)
            && matches!(resolved_at(self.resolved,self.file,token.index()),
                Some(Def::Planned(i)) if proverb_resolve::names::PLANNED[i as usize].0 == "ModelOf")
        {
            let args = segment
                .child(K::GenericArgs)
                .map(children)
                .unwrap_or_default();
            let [argument] = args.as_slice() else {
                return Err(unsupported(n, "a model type without one explicit argument"));
            };
            let receiver = self.traits.receiver(self, *argument)?;
            self.model_requirements(&receiver, *argument)?;
            return self.model(&receiver).ok_or_else(|| {
                unsupported(
                    *argument,
                    "this runtime model type outside its represented model context",
                )
            });
        }
        if let Some(value) = self.logical_variant(n, &[])? {
            return Ok(value);
        }
        if charter::primitive_path(self, &segments) {
            return Err(Box::new(
                Diagnostic::new(
                    codes::CHARTER_STEP_TERM,
                    format!("`{}` is a permission step", n.text(self.text)),
                    n.span(),
                    "a proposition requires a pure logical term",
                )
                .help("call the permission step as an action outside this proposition"),
            ));
        }
        if let Some(term) = self.traits.method(self, n)? {
            return Ok(term);
        }
        let token = if n.kind() == K::Ident {
            n
        } else {
            segments
                .last()
                .and_then(|s| {
                    s.children()
                        .find(|n| matches!(n.kind(), K::Ident | K::SelfLower))
                })
                .ok_or_else(|| unsupported(n, "this logical path"))?
        };
        let target = resolved_at(self.resolved, self.file, token.index());
        if !matches!(target, Some(Def::Item(_)))
            && segments
                .last()
                .is_some_and(|s| s.child(K::GenericArgs).is_some())
        {
            return Err(unsupported(n, "arguments on this logical type or value"));
        }
        match target {
            Some(Def::Local(local))
                if self
                    .local_values
                    .iter()
                    .any(|(decl, _, _)| *decl == local.decl) =>
            {
                let (_, value, depth) = self
                    .local_values
                    .iter()
                    .rev()
                    .find(|(decl, _, _)| *decl == local.decl)
                    .unwrap();
                Ok(traits::shifted(
                    value,
                    (self.parameters.len() - depth) as u32,
                    0,
                ))
            }
            Some(Def::Local(local)) if self.runtime_values.contains_key(&local.decl) => {
                match &self.runtime_values[&local.decl] {
                    sequence::RuntimeValue::Available(value, depth) => Ok(traits::shifted(
                        value,
                        (self.parameters.len() - depth) as u32,
                        0,
                    )),
                    sequence::RuntimeValue::Moved(at) => Err(Box::new(codes::used_moved(
                        token.text(self.text),
                        n.span(),
                        *at,
                    ))),
                    sequence::RuntimeValue::HeldBy(alias) => {
                        let name = token.text(self.text);
                        let held = &self.text[alias.start as usize..alias.end as usize];
                        Err(Box::new(codes::overlaps_alias(
                            name,
                            held,
                            name,
                            proverb_types::Mode::Mut,
                            false,
                            n.span(),
                            *alias,
                        )))
                    }
                    sequence::RuntimeValue::Uninitialized => Err(Box::new(codes::not_assigned(
                        token.text(self.text),
                        n.span(),
                        None,
                    ))),
                }
            }
            Some(Def::Local(local)) => self
                .parameters
                .iter()
                .rev()
                .position(|(decl, _)| *decl == local.decl)
                .map(|index| Term::Bound {
                    index: index as u32,
                })
                .ok_or_else(|| unsupported(n, "this logical local")),
            Some(Def::Item(item)) => {
                let id = self
                    .checked
                    .sigs
                    .fn_of_item
                    .get(&item)
                    .ok_or_else(|| unsupported(n, "this logical declaration"))?;
                let f = &self.checked.sigs.fns[id.0 as usize];
                if f.permission_step {
                    return Err(Box::new(
                        Diagnostic::new(
                            codes::CHARTER_STEP_TERM,
                            format!("`{}` is a permission step", f.name),
                            n.span(),
                            "a proposition requires a pure logical term",
                        )
                        .help("call the permission step as an action outside this proposition"),
                    ));
                }
                if !f.logic {
                    return Err(unsupported(n, "a runtime function in pure logical code"));
                }
                let name = self
                    .names
                    .fns
                    .get(id)
                    .ok_or_else(|| unsupported(n, "this logical library function"))?;
                let arguments = segments
                    .last()
                    .and_then(|s| s.child(K::GenericArgs))
                    .map(children)
                    .unwrap_or_default();
                if arguments.len() != f.generics.len() {
                    return Err(unsupported(
                        n,
                        "inferred or mismatched arguments of a logical function",
                    ));
                }
                let mut actual = vec![];
                for (parameter, a) in f.generics.iter().zip(arguments) {
                    if parameter.kind == proverb_types::GenericKind::Logical {
                        let parts = children(a);
                        let [segment] = parts.as_slice() else {
                            return Err(unsupported(a, "this logical value argument"));
                        };
                        if a.kind() != K::PathType
                            || segment.kind() != K::PathSeg
                            || !segment.child(K::Ident).is_some_and(|token| {
                                matches!(resolved_at(self.resolved, self.file, token.index()),
                                    Some(Def::Local(local)) if !local.type_namespace)
                            })
                            || segment.child(K::GenericArgs).is_some()
                        {
                            return Err(unsupported(
                                a,
                                "a logical value argument other than a named binding",
                            ));
                        }
                        actual.push(self.path(a)?);
                        continue;
                    }
                    let bounds = f.bounds.iter().filter(|b| b.arguments.is_empty()
                        && matches!(self.checked.sigs.interner.global_kind(b.receiver),proverb_types::Kind::Param(i) if f.generics[i as usize].decl==parameter.decl));
                    for bound in bounds.clone() {
                        let w = &self.resolved.world;
                        if (w.is_lang(bound.interface, "logic.equiv")
                            || w.is_lang(bound.interface, "logic.exact_equiv"))
                            && !self.traits.has_law(
                                self,
                                &self.traits.receiver(self, a)?,
                                bound.interface,
                                a,
                            )
                        {
                            let name = &w.item(bound.interface).name;
                            return Err(Box::new(Diagnostic::new(
                                proverb_types::codes::GENERIC_REQUIREMENT,
                                format!("this logical argument requires `{name}`"),
                                a.span(),
                                format!("missing `{name}`"),
                            )));
                        }
                    }
                    let required: Vec<_> = bounds
                        .map(|b| {
                            crate::source_std::logical_bound(
                                self.resolved,
                                self.checked,
                                b.interface,
                            )
                        })
                        .filter(|tr| self.traits.interfaces.contains_key(tr))
                        .collect();
                    if !logical_carrier(self.resolved, f.file, parameter) {
                        let receiver = self.traits.receiver(self, a)?;
                        self.traits.classes(self, &receiver, parameter, a)?;
                        if parameter_model(
                            self.resolved,
                            self.checked,
                            f.file,
                            self.resolved.world.file(f.file).parsed.tree.node(f.node),
                            parameter.decl,
                        ) || required
                            .iter()
                            .any(|tr| self.traits.interfaces[tr].self_model)
                        {
                            actual.push(self.model(&receiver).ok_or_else(|| {
                                unsupported(a, "this logical type argument's model")
                            })?);
                        }
                        for tr in required {
                            actual.push(self.traits.witness(self, &receiver, tr, a)?);
                        }
                        continue;
                    }
                    if a.kind() == K::PathType {
                        let last = a
                            .children()
                            .filter(|s| s.kind() == K::PathSeg)
                            .last()
                            .and_then(|s| s.child(K::Ident));
                        if last.is_some_and(|t| matches!(resolved_at(self.resolved,self.file,t.index()),
                            Some(Def::Builtin(i)) if proverb_resolve::names::BUILTIN[i as usize].1 == "prim")) {
                            return Err(unsupported(a,"a runtime type argument to a Logical parameter"));
                        }
                    }
                    let ty = self.ty(a)?;
                    if self.infer(ty.clone(), a)? != (Term::Sort { level: 1 }) {
                        return Err(unsupported(
                            a,
                            "universe-polymorphic logical type arguments",
                        ));
                    }
                    actual.push(ty);
                    if !required.is_empty() {
                        if !self.identity_snapshot_type(a) {
                            return Err(unsupported(
                                a,
                                "a type argument without pure Copy logical values",
                            ));
                        }
                        let receiver = self.traits.receiver(self, a)?;
                        for tr in required {
                            actual.push(self.traits.witness(self, &receiver, tr, a)?);
                        }
                    }
                }
                let _ = name;
                Ok(apps(c(&self.traits.function_name(*id, self.names)), actual))
            }
            Some(Def::Builtin(i)) => self.builtin(n, proverb_resolve::names::BUILTIN[i as usize].0),
            Some(Def::Planned(i)) => self.builtin(n, proverb_resolve::names::PLANNED[i as usize].0),
            _ => Err(unsupported(n, "this logical path")),
        }
    }
    fn builtin(&self, n: Node<'_>, name: &str) -> Result<Term> {
        match name {
            "Nat" | "Int" => Ok(c(name)),
            "Bool" | "bool" => Ok(c("Bool")),
            "Prop" => Ok(Term::Sort { level: 0 }),
            "True" | "False" => Ok(c(name)),
            _ => Err(unsupported(n, "this logical builtin")),
        }
    }
    fn ty(&mut self, n: Node<'_>) -> Result<Term> {
        match n.kind() {
            K::TupleType if children(n).is_empty() => Ok(cu("PUnit", vec![1])),
            K::ProofType => self.proposition(one(n)?),
            K::QualifiedType => self
                .traits
                .associated_type(self, n)?
                .ok_or_else(|| unsupported(n, "this qualified logical type")),
            K::PathType => {
                let last = n.children().filter(|s| s.kind() == K::PathSeg).last();
                let definition = last
                    .and_then(|seg| seg.child(K::Ident))
                    .and_then(|name| resolved_at(self.resolved, self.file, name.index()));
                if matches!(
                    definition,
                    Some(Def::Member)
                        | Some(Def::Local(proverb_resolve::Local {
                            kind: proverb_resolve::LocalKind::Associated,
                            type_namespace: true,
                            ..
                        }))
                ) && let Some(associated) = self.traits.associated_type(self, n)?
                {
                    return Ok(associated);
                }
                if let Some(segment) = last
                    && matches!(definition,
                        Some(Def::Builtin(i)) if proverb_resolve::names::BUILTIN[i as usize].0 == "Snap")
                {
                    return self.snapshot_type(n, segment);
                }
                if let Some(Def::Item(id)) = definition
                    && let Some(name) = self.names.logical_types.get(&id)
                {
                    if self.resolved.world.is_std_item(id, "perm", "Asset") {
                        if n.child(K::ValueArgs).is_some() {
                            return Err(unsupported(n, "value arguments to a resource location"));
                        }
                        let arguments = last
                            .and_then(|s| s.child(K::GenericArgs))
                            .map(children)
                            .unwrap_or_default();
                        let [charter] = arguments.as_slice() else {
                            return Err(unsupported(
                                n,
                                "a resource location without one resource type",
                            ));
                        };
                        let charter = *charter;
                        let receiver = self.traits.receiver(self, charter)?;
                        let charter_trait = self
                            .traits
                            .interfaces
                            .keys()
                            .copied()
                            .find(|id| self.resolved.world.is_std_item(*id, "perm", "Charter"))
                            .ok_or_else(|| {
                                unsupported(charter, "an asset with no checked Charter bound")
                            })?;
                        self.traits
                            .witness(self, &receiver, charter_trait, charter)?;
                        return Ok(app(c(name), self.ty(charter)?));
                    }
                    if n.child(K::ValueArgs).is_some()
                        || n.children().any(|s| s.child(K::GenericArgs).is_some())
                    {
                        return Err(unsupported(
                            n,
                            "arguments to an opaque logical type without parameters",
                        ));
                    }
                    return Ok(c(name));
                }
                if let Some(segment) = last
                    && Some(segment.index()) == n.child(K::PathSeg).map(|s| s.index())
                    && let Some(token) = segment.child(K::SelfUpper)
                    && let Some(scope) = self.scope()
                    && let Some(interface) = scope.trait_owner.or_else(|| {
                        let implementation = &self.checked.sigs.impls[scope.owner?.0 as usize];
                        match implementation.interface.as_ref()?.0 {
                            Def::Item(trait_id) => Some(trait_id),
                            _ => None,
                        }
                    })
                    && self
                        .traits
                        .interfaces
                        .get(&interface)
                        .is_some_and(|i| i.logical_carrier)
                {
                    let receiver = self.traits.receiver_deed(self, token)?;
                    return self
                        .model(&receiver)
                        .ok_or_else(|| unsupported(n, "this logical Self carrier type"));
                }
                if let Some(Def::Item(id)) = definition
                    && self.checked.sigs.adts.get(&id).is_some_and(|a| a.logical)
                {
                    if self.names.deed_records.contains(&id) {
                        return Err(unsupported(n, "a token record as a pure logical value"));
                    }
                    let receiver = self.traits.receiver(self, n)?;
                    self.model_requirements(&receiver, n)?;
                    return self
                        .model(&receiver)
                        .ok_or_else(|| unsupported(n, "this logical data type"));
                }
                let (generics, bounds) = self.generic_signature();
                if let Some(Def::Local(local)) = definition
                    && let Some(index) = generics.iter().position(|p| p.decl == local.decl)
                    && bounds.iter().any(|bound| {
                        self.checked.sigs.interner.global_kind(bound.receiver)
                            == proverb_types::Kind::Param(index as u32)
                            && self
                                .traits
                                .interfaces
                                .get(&bound.interface)
                                .is_some_and(|i| i.logical_carrier)
                    })
                {
                    return self
                        .model(&Receiver::Local(local.decl))
                        .ok_or_else(|| unsupported(n, "this logical charter type parameter"));
                }
                self.path(n)
            }
            K::ArrowType => {
                let parts = children(n);
                let [domain, range] = parts.as_slice() else {
                    return Err(unsupported(n, "this logical function type"));
                };
                let domain = self.ty(*domain)?;
                // The anonymous arrow binder shifts every enclosing source
                // parameter in its range. It has no source declaration token.
                self.parameters.push((u32::MAX, domain.clone()));
                let range = self.ty(*range);
                self.parameters.pop();
                Ok(pi(domain, range?))
            }
            _ => Err(unsupported(n, "this logical type")),
        }
    }
    fn proposition(&mut self, at: Node<'_>) -> Result<Term> {
        let term = self.expr(at)?;
        self.proposition_operand(term, at)
    }

    fn proposition_operand(&mut self, term: Term, at: Node<'_>) -> Result<Term> {
        if self.check(term.clone(), Term::Sort { level: 0 }) {
            Ok(term)
        } else if self.check(term.clone(), c("Bool")) {
            Ok(apps(cu("Eq", vec![1]), [c("Bool"), term, c("Bool.true")]))
        } else {
            Err(self.mismatch(at))
        }
    }

    fn read_model(&mut self, capture: Node<'_>) -> Result<Term> {
        let argument = model_argument(capture)?;
        model_place(self.resolved, self.file, argument)?;
        self.expr(argument)
    }

    fn final_read(&self, argument: Node<'_>) -> Result<Term> {
        let local = one(argument)
            .ok()
            .filter(|segment| segment.kind() == K::PathSeg && children(*segment).is_empty())
            .and_then(|segment| {
                segment
                    .children()
                    .find(|t| matches!(t.kind(), K::SelfLower | K::Ident))
            })
            .and_then(|t| resolved_at(self.resolved, self.file, t.index()));
        if let Some(Def::Local(local)) = local
            && argument.kind() == K::PathExpr
            && let Some((_, position)) = self
                .final_parameters
                .iter()
                .find(|(id, _)| *id == local.decl)
        {
            return Ok(Term::Bound {
                index: (self.parameters.len() - 1 - position) as u32,
            });
        }
        Err(unsupported(
            argument,
            "final outside a mutable parameter's postcondition",
        ))
    }

    fn logical_call_signature(
        &self,
        call: Node<'_>,
        target: Node<'_>,
    ) -> Option<&'a proverb_types::FnSig> {
        let id = self
            .current
            .and_then(|id| self.checked.bodies[id.0 as usize].as_ref())
            .and_then(|body| body.calls.get(&call.index()))
            .map(|actual| actual.function)
            .or_else(|| {
                let token = target
                    .children()
                    .filter(|node| node.kind() == K::PathSeg)
                    .last()?
                    .child(K::Ident)?;
                match resolved_at(self.resolved, self.file, token.index())? {
                    Def::Item(item) => self.checked.sigs.fn_of_item.get(&item).copied(),
                    Def::Local(local) => self
                        .checked
                        .sigs
                        .local_fns
                        .get(&(self.file, local.decl))
                        .copied(),
                    Def::Member => self
                        .traits
                        .method_target(self, target)
                        .ok()?
                        .map(|method| method.function),
                    _ => None,
                }
            })
            .or_else(|| {
                if target.kind() != K::QualifiedExpr {
                    return None;
                }
                self.traits
                    .method_target(self, target)
                    .ok()?
                    .map(|method| method.function)
            })?;
        Some(&self.checked.sigs.fns[id.0 as usize])
    }

    // Use the source receiver, even when two logical types have the same
    // representation. Only the selected standard trait can supply equality.
    fn equivalence(&self, n: Node<'_>) -> Result<Term> {
        let missing = || unsupported(n, "the declared equivalence of this logical type");
        let body = self
            .current
            .and_then(|id| {
                self.checked.logical[id.0 as usize]
                    .as_ref()
                    .or(self.checked.bodies[id.0 as usize].as_ref())
            })
            .ok_or_else(missing)?;
        let call = body.calls.get(&n.index()).ok_or_else(missing)?;
        let tr = self
            .resolved
            .world
            .lang_item("logic.partial_equiv")
            .ok_or_else(missing)?;
        if self.checked.sigs.fns[call.function.0 as usize].trait_owner != Some(tr) {
            return Err(missing());
        }
        let view = proverb_types::View {
            global: &self.checked.sigs.interner,
            local: &body.local,
        };
        let ty = *call.arguments.first().ok_or_else(missing)?;
        let carrier = match view.kind(ty) {
            proverb_types::Kind::Associated(owner, _, args)
                if Some(owner) == self.checked.sigs.model_trait =>
            {
                view.list(args)[0]
            }
            _ => ty,
        };
        let receiver =
            Receiver::from_view(view, carrier, self.generic_signature().0).ok_or_else(missing)?;
        self.traits
            .logical_member(self, n, receiver, tr, call.function)
    }

    fn expr(&mut self, n: Node<'_>) -> Result<Term> {
        match n.kind() {
            K::PathExpr | K::PathType | K::Ident => self.path(n),
            K::QualifiedExpr => self
                .traits
                .method(self, n)?
                .ok_or_else(|| unsupported(n, "this qualified logical member")),
            K::ParenExpr | K::ExprStmt => self.expr(one(n)?),
            K::TupleExpr if children(n).is_empty() => Ok(cu("PUnit.unit", vec![1])),
            K::StructExpr => self.opaque_constructor(n),
            K::FieldExpr => self.model_field(n),
            K::IfExpr => self.logical_conditional(n, None),
            K::MatchExpr => self.logical_match(n, None),
            K::UnfoldExpr => self.unfold(one(n)?),
            K::ModelExpr => self.read_model(n),
            K::FinalExpr => self.final_read(one(n)?),
            K::SnapExpr => self.snapshot_read(n),
            K::Block => self.inferred_block(n),
            K::ClosureExpr => self.logical_closure(n, None),
            K::QuantExpr => self.logical_forall(n),
            K::ProveExpr => self.prove_expression(n),
            K::PrefixExpr if n.child(K::Bang).is_some() => {
                let operand = one(n)?;
                let value = self.expr(operand)?;
                if self.check(value.clone(), Term::Sort { level: 0 }) {
                    return Ok(pi(value, c("False")));
                }
                if self.check(value.clone(), c("Bool")) {
                    return Ok(apps(
                        cu("Bool.rec", vec![1]),
                        [
                            lam(c("Bool"), c("Bool")),
                            c("Bool.true"),
                            c("Bool.false"),
                            value,
                        ],
                    ));
                }
                Err(unsupported(operand, "logical negation at this type"))
            }
            K::Lit => {
                let token = n
                    .children()
                    .next()
                    .ok_or_else(|| unsupported(n, "this logical literal"))?;
                match token.kind() {
                    K::True => Ok(c("Bool.true")),
                    K::False => Ok(c("Bool.false")),
                    K::Char => {
                        let scalar = proverb_syntax::lex::character_value(token.text(self.text))
                            .ok_or_else(|| unsupported(n, "an invalid character literal"))?;
                        Ok(Term::Nat {
                            value: scalar.to_string(),
                        })
                    }
                    K::Int => {
                        let value = token.text(self.text).replace('_', "");
                        if value.bytes().all(|c| c.is_ascii_digit()) {
                            Ok(Term::Nat { value })
                        } else {
                            Err(unsupported(n, "this logical integer spelling"))
                        }
                    }
                    _ => Err(unsupported(n, "this logical literal")),
                }
            }
            K::CallExpr => {
                let target = children(n)
                    .into_iter()
                    .find(|n| n.kind() != K::Args)
                    .ok_or_else(|| unsupported(n, "this logical call"))?;
                if capture_builtin(self.resolved, self.file, target) == Some("final") {
                    return self.final_read(final_operand(n)?);
                }
                let args = n.child(K::Args).map(children).unwrap_or_default();
                if let Some(value) = self.logical_variant(target, &args)? {
                    return Ok(value);
                }
                if let Some(value) = self.equality_helper(n, target)? {
                    return Ok(value);
                }
                let mut f = self.expr(target)?;
                let signature = (!args.is_empty())
                    .then(|| self.logical_call_signature(n, target))
                    .flatten();
                for (position, argument) in args.into_iter().enumerate() {
                    let ty = self.infer(f.clone(), target)?;
                    let Term::Pi { domain, .. } = ty else {
                        return Err(self.mismatch(argument));
                    };
                    let source = if signature
                        .and_then(|signature| signature.params.get(position))
                        .is_some_and(|param| param.mode == proverb_types::Mode::Shr)
                    {
                        if argument.kind() != K::RefExpr || argument.child(K::Mut).is_some() {
                            return Err(Box::new(Diagnostic::new(
                                proverb_types::codes::WRONG_MODE,
                                "this logical argument must be passed by `&`",
                                argument.span(),
                                "expected a shared borrow",
                            )));
                        }
                        let place = one(argument)?;
                        if !logical_local_place(self.resolved, self.file, place) {
                            return Err(Box::new(Diagnostic::new(
                                proverb_types::codes::NOT_A_PLACE,
                                "only a place can be borrowed",
                                place.span(),
                                "bind this value before borrowing it",
                            )));
                        }
                        place
                    } else {
                        argument
                    };
                    let value = self.logical_value(source, &domain, argument)?;
                    f = app(f, value);
                }
                Ok(f)
            }
            K::BinExpr => {
                let es = children(n);
                if es.len() != 2 {
                    return Err(unsupported(n, "this logical operator"));
                }
                let a = self.expr(es[0])?;
                let b = self.expr(es[1])?;
                let op = n
                    .children()
                    .filter(|n| n.is_token())
                    .map(|n| n.text(self.text))
                    .collect::<String>();
                match op.as_str() {
                    "+" | "-" | "*" | "<=" => Ok(apps(
                        c(match op.as_str() {
                            "+" => "Nat.add",
                            "-" => "Nat.sub",
                            "*" => "Nat.mul",
                            _ => "Nat.le",
                        }),
                        [a, b],
                    )),
                    "<" => Ok(apps(c("Nat.le"), [app(c("Nat.succ"), a), b])),
                    ">" => Ok(apps(c("Nat.le"), [app(c("Nat.succ"), b), a])),
                    ">=" => Ok(apps(c("Nat.le"), [b, a])),
                    "===" | "!==" | "==" | "!=" => {
                        let ty = self.infer(a.clone(), es[0])?;
                        if matches!(op.as_str(), "==" | "!=")
                            && !matches!(&ty, Term::Constant {name,levels} if levels.is_empty() && matches!(name.as_str(), "Nat" | "Int" | "Bool"))
                        {
                            let equiv = self.equivalence(n)?;
                            let relation = apps(equiv, [a, b]);
                            return Ok(if op == "!=" {
                                pi(relation, c("False"))
                            } else {
                                relation
                            });
                        }
                        let sort = self.infer(ty.clone(), es[0])?;
                        let Term::Sort { level } = sort else {
                            return Err(self.mismatch(n));
                        };
                        let equality = apps(cu("Eq", vec![level]), [ty, a, b]);
                        Ok(if matches!(op.as_str(), "!=" | "!==") {
                            pi(equality, c("False"))
                        } else {
                            equality
                        })
                    }
                    "&&" | "||" => Ok(apps(c(if op == "&&" { "And" } else { "Or" }), [a, b])),
                    "<==>" => {
                        let left = self.proposition_operand(a, es[0])?;
                        let right = self.proposition_operand(b, es[1])?;
                        let forward = pi(left.clone(), traits::shifted(&right, 1, 0));
                        let backward = pi(right, traits::shifted(&left, 1, 0));
                        Ok(apps(c("And"), [forward, backward]))
                    }
                    "==>" => {
                        if !self.check(a.clone(), Term::Sort { level: 0 })
                            || !self.check(b.clone(), Term::Sort { level: 0 })
                        {
                            return Err(self.mismatch(n));
                        }
                        Ok(pi(a, traits::shifted(&b, 1, 0)))
                    }
                    _ => Err(unsupported(n, "this logical operator")),
                }
            }
            _ => Err(unsupported(n, "this logical expression")),
        }
    }
    fn proof(&mut self, original_goal: &Term) -> Option<Term> {
        if let Some(proof) = self.rewrite_snapshot_proof(original_goal) {
            return Some(proof);
        }
        if let Some(proof) = self.proof_base(original_goal) {
            return Some(proof);
        }
        if let Some(proof) = self.proof_rewritten(original_goal) {
            return Some(proof);
        }
        let (depth, conditions) = self.join_conditions.take()?;
        let current = conditions
            .iter()
            .map(|c| traits::shifted(c, (self.parameters.len() - depth) as u32, 0))
            .collect::<Vec<_>>();
        let proof = control_sequence::proof_by_join_cases(self, original_goal, &current);
        self.join_conditions = Some((depth, conditions));
        proof
    }
    fn logical_value(&mut self, body: Node<'_>, ty: &Term, result: Node<'_>) -> Result<Term> {
        if body.kind() == K::ParenExpr {
            return self.logical_value(one(body)?, ty, result);
        }
        if body.kind() == K::WitnessExpr {
            return self.proposition_constructor(body, ty);
        }
        if body.kind() == K::ClosureExpr {
            let value = self.logical_closure(body, Some(ty))?;
            return self.convert(value, ty).ok_or_else(|| self.mismatch(body));
        }
        if body.kind() == K::IfExpr {
            return self.logical_conditional(body, Some(ty));
        }
        if body.kind() == K::MatchExpr {
            return self.logical_match(body, Some(ty));
        }
        if body.kind() == K::Block {
            return self.logical_block(body, ty, result);
        }
        let value = if body.kind() == K::Hole {
            if self.infer(ty.clone(), result)? != (Term::Sort { level: 0 }) {
                return Err(Box::new(
                    Diagnostic::new(
                        proverb_types::codes::MISMATCH,
                        "a hole can only stand for a proof",
                        body.span(),
                        "a value is required here",
                    )
                    .also(result.span(), "this result is not a proof")
                    .help("write the logical value that this function returns"),
                ));
            }
            self.proof(ty).ok_or_else(|| {
                Box::new(codes::logical_proof(
                    body.span(),
                    result.text(self.text),
                    result.span(),
                ))
            })?
        } else {
            self.expr(body)?
        };
        self.convert(value, ty).ok_or_else(|| self.mismatch(body))
    }
    fn logical_block(
        &mut self,
        block: Node<'_>,
        expected: &Term,
        result: Node<'_>,
    ) -> Result<Term> {
        let rewrites = self.rewrites.len();
        let local_values = self.local_values.len();
        let answer = (|| {
            let statements = children(block);
            let Some((tail, prefix)) = statements.split_last() else {
                return Err(unsupported(block, "an empty logical body"));
            };
            if let Some(semi) = tail.child(K::Semi) {
                return Err(Box::new(
                    Diagnostic::new(
                        proverb_types::codes::MISMATCH,
                        "this block discards its final value",
                        semi.span(),
                        "the semicolon discards this value",
                    )
                    .also(result.span(), "the function requires this result")
                    .help("remove the final semicolon to return the value"),
                ));
            }
            self.logical_block_steps(prefix, one(*tail)?, expected, result)
        })();
        self.local_values.truncate(local_values);
        self.rewrites.truncate(rewrites);
        answer
    }
    fn logical_block_steps(
        &mut self,
        prefix: &[Node<'_>],
        tail: Node<'_>,
        goal: &Term,
        result: Node<'_>,
    ) -> Result<Term> {
        let mut checks = Vec::new();
        let mut destructured = None;
        for (index, statement) in prefix.iter().copied().enumerate() {
            if statement.kind() == K::LetStmt
                && let Some(pattern) = statement.child(K::WitnessPat)
            {
                destructured = Some(self.destructure_proposition(
                    statement,
                    pattern,
                    goal,
                    |cx, goal| cx.logical_block_steps(&prefix[index + 1..], tail, goal, result),
                )?);
                break;
            }
            checks.push(self.logical_statement(statement)?);
        }
        let value = match destructured {
            Some(value) => value,
            None => self.logical_value(tail, goal, result)?,
        };
        Ok(sequence::checked_lets(checks, value))
    }
    fn logical_statement(&mut self, statement: Node<'_>) -> Result<(Term, Term)> {
        if let Some(checked) = self.assign_kept(statement)? {
            return Ok(checked);
        }
        match statement.kind() {
            K::MatchExpr if statement.child(K::MatchArm).is_none() => {
                let subject = one(statement)?;
                let ty = c("False");
                let witness = self.logical_value(subject, &ty, subject)?;
                self.local_values
                    .push((u32::MAX, witness.clone(), self.parameters.len()));
                Ok((ty, witness))
            }
            K::RewriteStmt => self.add_rewrite(statement),
            K::ExprStmt => {
                let mut expression = one(statement)?;
                while expression.kind() == K::ParenExpr {
                    expression = one(expression)?;
                }
                let value = self.expr(expression)?;
                let ty = self.infer(value.clone(), expression)?;
                if !self.check(ty.clone(), Term::Sort { level: 0 }) {
                    return Err(unsupported(statement, "this non-proof logical statement"));
                }
                if expression.kind() == K::ProveExpr {
                    self.local_values
                        .push((u32::MAX, value.clone(), self.parameters.len()));
                }
                Ok((ty, value))
            }
            K::LetStmt => {
                let name = statement
                    .child(K::IdentPat)
                    .and_then(|p| p.child(K::Ident))
                    .ok_or_else(|| unsupported(statement, "this logical binding pattern"))?;
                let mut after_eq = false;
                let value = statement
                    .children()
                    .find(|n| {
                        if n.kind() == K::Eq {
                            after_eq = true;
                            return false;
                        }
                        after_eq && !n.is_token()
                    })
                    .ok_or_else(|| unsupported(statement, "an uninitialized logical binding"))?;
                let annotation = statement
                    .children()
                    .skip_while(|n| n.kind() != K::Colon)
                    .skip(1)
                    .find(|n| !n.is_token());
                let source_value = value;
                let (ty, value) = if let Some(annotation) = annotation {
                    let ty = self.ty(annotation)?;
                    let value = self.logical_value(value, &ty, annotation)?;
                    (ty, value)
                } else {
                    let value_term = self.expr(value)?;
                    let ty = self.infer(value_term.clone(), value)?;
                    (ty, value_term)
                };
                self.remember_model(name.index(), annotation, Some(source_value));
                self.local_values
                    .push((name.index(), value.clone(), self.parameters.len()));
                Ok((ty, value))
            }
            _ => Err(unsupported(statement, "this logical statement")),
        }
    }
    fn visible_proof_parameters(&self) -> Vec<Term> {
        if let Some((depth, facts)) = &self.visible_facts {
            facts
                .iter()
                .map(|p| traits::shifted(p, (self.parameters.len() - depth) as u32, 0))
                .chain((0..self.parameters.len() - depth).map(|i| Term::Bound { index: i as u32 }))
                .collect::<Vec<_>>()
        } else {
            (0..self.parameters.len())
                .map(|index| Term::Bound {
                    index: index as u32,
                })
                .collect::<Vec<_>>()
        }
    }

    fn proof_base(&mut self, original_goal: &Term) -> Option<Term> {
        let (head, arguments) = search::spine(original_goal);
        if let (Term::Constant { name, levels }, [ty, left, right]) = (head, arguments.as_slice())
            && name == "Eq"
        {
            if left == right {
                let refl = apps(
                    cu("Eq.refl", levels.clone()),
                    [(*ty).clone(), (*left).clone()],
                );
                if self.check(refl.clone(), original_goal.clone()) {
                    return Some(refl);
                }
            }
            if let Some(proof) = self.opaque_field_equation(left)
                && self.check(proof.clone(), original_goal.clone())
            {
                return Some(proof);
            }
        }
        let reduced = self
            .environment
            .reduce_type(self.close(original_goal.clone(), false))
            .ok()?;
        let mut goal = &reduced;
        for _ in &self.parameters {
            let Term::Pi { body, .. } = goal else {
                return None;
            };
            goal = body;
        }
        let mut candidates = self.visible_proof_parameters();
        let mut visible_arguments = candidates.clone();
        for value in self.runtime_values.values() {
            if let sequence::RuntimeValue::Available(value, depth) = value {
                let value = traits::shifted(value, (self.parameters.len() - depth) as u32, 0);
                if !visible_arguments.contains(&value) {
                    visible_arguments.push(value);
                }
            }
        }
        candidates.extend(self.local_values.iter().map(|(_, value, depth)| {
            traits::shifted(value, (self.parameters.len() - depth) as u32, 0)
        }));
        candidates.push(c("True.intro"));
        if let Term::Pi { domain, body } = goal {
            self.parameters.push((u32::MAX, (**domain).clone()));
            let proof = self.proof(body);
            self.parameters.pop();
            if let Some(proof) = proof {
                candidates.push(lam((**domain).clone(), proof));
            }
        }
        let mut head = goal;
        let mut arguments = vec![];
        while let Term::App { r#fn, arg } = head {
            arguments.push((**arg).clone());
            head = r#fn;
        }
        arguments.reverse();
        if let Term::Constant { name, levels } = head {
            match (name.as_str(), arguments.as_slice()) {
                ("Eq", [ty, left, _]) => candidates.push(apps(
                    cu("Eq.refl", levels.clone()),
                    [ty.clone(), left.clone()],
                )),
                ("Nat.le", [left, right]) => {
                    candidates.push(app(c("Nat.le.refl"), left.clone()));
                    candidates.extend(search::numeral_order(left, right));
                }
                ("And", [left, right]) => {
                    if let (Some(l), Some(r)) = (self.proof(left), self.proof(right)) {
                        candidates.push(apps(c("And.intro"), [left.clone(), right.clone(), l, r]));
                    }
                }
                ("Or", [left, right]) => {
                    if let Some(proof) = self.proof(left) {
                        candidates.push(apps(c("Or.inl"), [left.clone(), right.clone(), proof]));
                    } else if let Some(proof) = self.proof(right) {
                        candidates.push(apps(c("Or.inr"), [left.clone(), right.clone(), proof]));
                    }
                }
                _ => {}
            }
        }
        if let Some(proof) = self.first_proof_candidate(&candidates, goal, original_goal) {
            return Some(proof);
        }
        // Witness projections carry the full dependent method telescope.
        // Build them only when local facts and primitive certificates fail.
        let first_law = candidates.len();
        for (receiver, tr, position) in &self.witness_parameters {
            let interface = &self.traits.interfaces[tr];
            let Some(inputs) = interface.inputs_at(self, receiver) else {
                continue;
            };
            let members = interface.members_at(&inputs);
            let witness = Term::Bound {
                index: (self.parameters.len() - 1 - position) as u32,
            };
            for (index, _) in members.iter().enumerate().filter(|(_, m)| m.level == 0) {
                let law = traits::projection(&members, index, witness.clone());
                candidates.push(law.clone());
                // A zero-argument member may return a quantified proof. Its
                // result must be applied explicitly; it is not a source formal.
                if members[index].function.is_some_and(|function| {
                    !self.checked.sigs.fns[function.0 as usize].params.is_empty()
                }) {
                    for argument in &visible_arguments {
                        candidates.push(app(law.clone(), argument.clone()));
                    }
                }
            }
        }
        if let Some(proof) =
            self.first_proof_candidate(&candidates[first_law..], goal, original_goal)
        {
            return Some(proof);
        }
        if let Some(proof) = self.proof_from_facts(original_goal, &candidates) {
            return Some(proof);
        }
        let (Term::Constant { name, levels }, [left, right]) = (head, arguments.as_slice()) else {
            return None;
        };
        if name != "Nat.le" || !levels.is_empty() {
            return None;
        }
        // A closed match can expose an inequality with a constructor
        // projection as its operand. Compute the operands before proposing
        // a numeral certificate, then check it against the original goal.
        let left = self.comparison_form(left)?;
        let right = self.comparison_form(right)?;
        self.convert(search::numeral_order(&left, &right)?, original_goal)
    }

    fn first_proof_candidate(
        &mut self,
        candidates: &[Term],
        goal: &Term,
        original: &Term,
    ) -> Option<Term> {
        candidates.iter().find_map(|candidate| {
            if self.possible_bound_candidate(candidate, goal) {
                self.convert(candidate.clone(), original)
            } else {
                None
            }
        })
    }
}

fn any_descendant(n: Node<'_>, test: &mut impl FnMut(Node<'_>) -> bool) -> bool {
    n.kind() != K::FnItem
        && (test(n)
            || n.children()
                .filter(|n| !n.is_token())
                .any(|n| any_descendant(n, test)))
}

/// A local proof can consume the guarantee of a typed callee even when the
/// caller declares no guarantee of its own. Nested functions are separate.
pub(super) fn consumes_guarantee(decl: Node<'_>) -> bool {
    decl.child(K::Gives).is_some_and(has_proof_item)
        || decl
            .child(K::Block)
            .is_some_and(|block| any_descendant(block, &mut |node| node.kind() == K::ProveExpr))
}

/// Logical calls, explicit proof code and model-typed capture equalities select
/// the typed path for the complete guarantee. Failure never falls back to search.
pub(crate) fn typed_postcondition(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    id: FnId,
) -> bool {
    use proverb_types::ty::Store;
    let f = &checked.sigs.fns[id.0 as usize];
    if f.logic {
        return false;
    }
    let file = resolved.world.file(f.file);
    let decl = file.parsed.tree.node(f.node);
    // A bodyless trusted binding has a separately validated Core contract.
    // A marked source body still establishes its own typed guarantees.
    if decl.child(K::TrustedNote).is_some() && decl.child(K::Block).is_none() {
        return false;
    }
    if f.ret_mode == proverb_types::items::Mode::Mut
        && decl.child(K::Block).is_some()
        && decl.child(K::Gives).is_some_and(has_proof_item)
    {
        return true;
    }
    if !f.permission_step
        && names.deed_steps.contains(&id.0)
        && [K::Needs, K::Gives]
            .into_iter()
            .any(|clause| decl.child(clause).is_some_and(has_proof_item))
    {
        return true;
    }
    // Mixed deed calls check explicit logical parameters in the deed telescope.
    if crate::has_proof_inputs(f)
        && decl.child(K::Block).is_some()
        && !charter::has_deed_signature(resolved, checked, names, f)
    {
        return true;
    }
    let simple_match_context = decl.child(K::Needs).is_none()
        && f.params
            .iter()
            .all(|p| p.mode != proverb_types::items::Mode::Mut)
        && !f
            .receiver
            .is_some_and(|(mode, _)| mode == proverb_types::items::Mode::Mut);
    let body = checked.bodies[id.0 as usize].as_ref();
    let capture_ty = |mut n: Node<'_>, explicit: bool| {
        while n.kind() == K::ParenExpr {
            n = one(n).ok()?;
        }
        if explicit && capture_form(resolved, f.file, n) == Some("model") {
            n = model_argument(n).ok()?;
        }
        if n.kind() != K::PathExpr {
            return None;
        }
        let token = n
            .child(K::PathSeg)?
            .children()
            .find(|c| matches!(c.kind(), K::Ident | K::SelfLower))?;
        let Def::Local(local) = resolved_at(resolved, f.file, token.index())? else {
            return None;
        };
        if local.kind == proverb_resolve::LocalKind::Result {
            return Some(f.ret);
        }
        body.and_then(|body| body.locals.get(&local.decl).map(|local| local.ty))
            .or_else(|| f.params.iter().find(|p| p.decl == local.decl).map(|p| p.ty))
            .or_else(|| {
                f.receiver
                    .filter(|(_, deed)| *deed == local.decl)
                    .and(f.self_ty)
            })
    };
    let view = body.map(|body| proverb_types::ty::View {
        global: &checked.sigs.interner,
        local: &body.local,
    });
    let kind = |ty| {
        view.as_ref()
            .map_or_else(|| checked.sigs.interner.kind(ty), |view| view.kind(ty))
    };
    let model_leaf = |mut ty| {
        let mut shared = false;
        while let proverb_types::Kind::Adt(item, args) = kind(ty)
            && resolved.world.is_std_item(item, "lifetime", "Ref")
            && let [_, referent] = view.as_ref().map_or_else(
                || checked.sigs.interner.global_list(args),
                |view| view.list(args),
            )
        {
            ty = *referent;
            shared = true;
        }
        (ty, shared)
    };
    // These equations have an ordinary Core contract from the sealed shared
    // reference bindings. Other model expressions still need certificates.
    let shared_model_eq = |mut n: Node<'_>| {
        while n.kind() == K::ParenExpr {
            let Ok(inner) = one(n) else { return false };
            n = inner;
        }
        if n.kind() != K::BinExpr
            || !n
                .children()
                .any(|t| t.is_token() && t.text(&file.text) == "===")
        {
            return false;
        }
        let operands = children(n);
        let [left, right] = operands.as_slice() else {
            return false;
        };
        let (Some(left), Some(right)) = (capture_ty(*left, true), capture_ty(*right, true)) else {
            return false;
        };
        let (left, left_shared) = model_leaf(left);
        let (right, right_shared) = model_leaf(right);
        (left_shared || right_shared) && left == right
    };
    let is_false = |def| {
        matches!(def, Def::Planned(i)
        if proverb_resolve::names::PLANNED[i as usize].0 == "False")
    };
    let logical_use = |n: Node<'_>| {
        if typed_formula(n, resolved, f.file, &shared_model_eq) {
            return true;
        }
        let span = n.span();
        resolved.files[f.file.0 as usize].uses.iter().any(|u| {
            let at = file.parsed.tree.node(u.at).span();
            if at.start < span.start || at.end > span.end {
                return false;
            }
            match u.def {
                def if is_false(def) => true,
                Def::Member => true,
                Def::Item(item)
                    if resolved.world.item(item).kind == proverb_resolve::ItemKind::Prop =>
                {
                    true
                }
                Def::Item(item) => checked
                    .sigs
                    .fn_of_item
                    .get(&item)
                    .is_some_and(|id| checked.sigs.fns[id.0 as usize].logic),
                Def::Builtin(i) => {
                    matches!(
                        proverb_resolve::names::BUILTIN[i as usize].0,
                        "True" | "False"
                    )
                }
                _ => false,
            }
        })
    };
    // Explicit equation/proof values need the typed certificate path even
    // when the function exports no guarantee. Bare arithmetic `prove` retains
    // its existing core-search path unless another construct selects this one.
    if decl.child(K::Block).is_some_and(|block| {
        any_descendant(block, &mut |n| {
            matches!(n.kind(), K::SnapExpr | K::FinalExpr)
                || (n.kind() == K::MatchArm && n.child(K::Ident).is_some())
                || (simple_match_context
                    && n.kind() == K::MatchExpr
                    && (n
                        .children()
                        .any(|arm| arm.kind() == K::MatchArm && arm.child(K::If).is_some())
                        || n.children()
                            .find(|part| !part.is_token() && part.kind() != K::MatchArm)
                            .and_then(|scrutinee| body?.exprs.get(&scrutinee.index()).copied())
                            .is_some_and(|ty| kind(ty) == proverb_types::Kind::Bool))
                    && any_descendant(n, &mut |part| part.kind() == K::ProveExpr))
                || n.kind() == K::RewriteStmt
                || logical_call_statement(
                    resolved,
                    checked,
                    checked.bodies[id.0 as usize].as_ref(),
                    f.file,
                    n,
                )
                || (n.kind() == K::LetStmt
                    && (n.child(K::ProofType).is_some() || entry_proof_statement(n)))
                || children(n).iter().any(|c| {
                    let mut c = *c;
                    while c.kind() == K::ParenExpr && children(c).len() == 1 {
                        c = children(c)[0];
                    }
                    c.kind() == K::UnfoldExpr
                        || (c.kind() == K::ProveExpr
                            && (n.kind() == K::LetStmt
                                || children(c)
                                    .iter()
                                    .any(|n| !matches!(n.kind(), K::ParenExpr | K::Hole))
                                || logical_use(c)))
                })
        })
    }) {
        return true;
    }
    fn typed_formula(
        n: Node<'_>,
        resolved: &Resolved,
        file: FileId,
        shared: &impl Fn(Node<'_>) -> bool,
    ) -> bool {
        if n.kind() == K::FnItem || (n.kind() == K::BinExpr && shared(n)) {
            return false;
        }
        (n.kind() == K::BinExpr && n.child(K::Implies).is_some())
            || capture_form(resolved, file, n) == Some("model")
            || n.children()
                .filter(|n| !n.is_token())
                .any(|n| typed_formula(n, resolved, file, shared))
    }
    // An equality between aggregate/generic captures must use their real model
    // types even when there is no explicit proof statement in the body. Routing
    // follows resolved declaration identity, not the spelling of a variable.
    let requires_model = |ty| {
        matches!(
            kind(ty),
            proverb_types::Kind::Adt(..) | proverb_types::Kind::Param(_)
        )
    };
    let typed_relation = |clause| {
        let has_model = f.params.iter().any(|p| requires_model(p.ty))
            || requires_model(f.ret)
            || f.self_ty.is_some_and(requires_model);
        any_descendant(clause, &mut |n| {
            matches!(n.kind(), K::SnapExpr | K::FinalExpr | K::MatchExpr)
                || n.kind() == K::BinExpr
                    && has_model
                    && n.child(K::EqEqEq).is_some()
                    && !shared_model_eq(n)
                    && children(n)
                        .into_iter()
                        .filter_map(|n| capture_ty(n, false))
                        .any(requires_model)
        })
    };
    if decl.child(K::Needs).is_some_and(|needs| {
        children(needs)
            .iter()
            .filter(|item| item.child(K::ProofType).is_some())
            .any(|item| logical_use(*item) || typed_relation(*item))
    }) {
        return true;
    }
    let Some(gives) = decl.child(K::Gives) else {
        return false;
    };
    if typed_relation(gives) || typed_formula(gives, resolved, f.file, &shared_model_eq) {
        return true;
    }
    let span = gives.span();
    // Contract calls are not in the runtime BodyCall table. A deferred member
    // call must take the typed path; that path resolves its trait declaration
    // and rejects unsupported or runtime-only members without a search fallback.
    fn member_call(resolved: &Resolved, file: FileId, n: Node<'_>) -> bool {
        if n.kind() == K::CallExpr
            && let Some(target) = children(n).into_iter().find(|c| c.kind() != K::Args)
        {
            let deed = match target.kind() {
                K::QualifiedExpr => target.child(K::Ident),
                K::PathExpr => target
                    .children()
                    .filter(|s| s.kind() == K::PathSeg)
                    .last()
                    .and_then(|s| s.child(K::Ident)),
                _ => None,
            };
            if deed.is_some_and(|t| resolved_at(resolved, file, t.index()) == Some(Def::Member)) {
                return true;
            }
        }
        children(n)
            .into_iter()
            .any(|c| member_call(resolved, file, c))
    }
    if member_call(resolved, f.file, gives) {
        return true;
    }
    resolved.files[f.file.0 as usize].uses.iter().any(|u| {
        let at = file.parsed.tree.node(u.at).span();
        if at.start < span.start || at.end > span.end {
            return false;
        }
        if is_false(u.def) {
            return true;
        }
        let Def::Item(item) = u.def else {
            return false;
        };
        resolved.world.item(item).kind == proverb_resolve::ItemKind::Prop
            || checked
                .sigs
                .fn_of_item
                .get(&item)
                .is_some_and(|id| checked.sigs.fns[id.0 as usize].logic)
    })
}

pub(crate) struct BodyInputs<'a> {
    pub proofs: &'a crate::HashMap<FnId, crate::lower::ProofSites>,
    pub typed_contracts: &'a [Option<bool>],
    pub charter_sites: &'a [(FnId, Vec<crate::lower::CharterSite>)],
    pub asset_representations: &'a [AssetRepresentation],
}

/// Returns exactly the function declarations handled here, including failures
/// already diagnosed. Unsupported generic/charter forms retain the existing
/// explicit gap diagnostic; they are never erased as though checked.
pub(crate) fn elaborate(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    inputs: BodyInputs<'_>,
    program: &mut proverb_core::Program,
    diags: &mut Vec<(FileId, Diagnostic)>,
    mut cache: Option<&mut crate::replay::ProofCache<'_>>,
) -> BTreeSet<u32> {
    let BodyInputs {
        proofs: proof_sites,
        typed_contracts,
        charter_sites,
        asset_representations,
    } = inputs;
    let previous_errors = diags.len();
    let previous_definitions = program.logical_definitions.len();
    let mut traits = Traits::new(resolved, checked, names, program, diags);
    // Candidate identities are available to obligation construction. Their
    // definitions still have to be admitted in dependency order, and the core
    // independently checks every witness. Failed source exposes no annotation.
    annotate_traits(&traits, program, names, checked);
    let mut typed = BTreeSet::new();
    let mut runtime_targets = BTreeMap::new();
    for (i, f) in checked.sigs.fns.iter().enumerate() {
        let id = FnId(i as u32);
        if f.logic || !names.fns.contains_key(&id) {
            continue;
        }
        if typed_contracts[i].unwrap_or_else(|| typed_postcondition(resolved, checked, names, id))
            || runtime::declared_member(checked, id).is_some_and(|declared| {
                typed_contracts[declared.0 as usize]
                    .unwrap_or_else(|| typed_postcondition(resolved, checked, names, declared))
            })
        {
            // Most runtime functions do not carry typed proof code. Avoid a
            // program-wide declaration search for each such ordinary function.
            let Some(target) = runtime::Target::find(checked, names, program, id) else {
                continue;
            };
            typed.insert(id.0);
            runtime_targets.insert(id.0, target);
            traits.tasks.insert(
                id.0,
                traits::Task {
                    function: Some(id),
                    proposition: None,
                    default_for: None,
                    witness_for: None,
                    file: f.file,
                    name: format!("$source contract {}", id.0),
                },
            );
        }
    }
    let previous_posts: Vec<_> = runtime_targets
        .values()
        .map(|target| (*target, target.postcondition(program)))
        .collect();
    use runtime::TaskPart::{Certificate, Definition as Body, Predicate};
    let mut prepared_exports = BTreeSet::new();
    let task_names = traits
        .tasks
        .iter()
        .map(|(id, t)| (t.name.as_str(), *id))
        .collect::<std::collections::HashMap<_, _>>();
    let dependency = |id| {
        if typed.contains(&id) {
            Predicate(id)
        } else {
            Body(id)
        }
    };
    let mut dependencies = BTreeMap::new();
    for id in traits.tasks.keys().copied() {
        let full = || traits.dependencies(resolved, checked, names, Body(id), &typed, &task_names);
        if typed.contains(&id) {
            let mut header =
                traits.dependencies(resolved, checked, names, Predicate(id), &typed, &task_names);
            if let Some(declared) = runtime::declared_member(checked, FnId(id))
                && typed.contains(&declared.0)
            {
                header.insert(declared.0);
            }
            dependencies.insert(
                Predicate(id),
                header.into_iter().map(dependency).collect::<BTreeSet<_>>(),
            );
            let (function, _) = runtime_targets[&id].data(program);
            // A required trait member declares a predicate, but has no body to
            // certify. Every other runtime task must check its own body.
            if function.body.is_none() && checked.sigs.fns[id as usize].trait_owner.is_some() {
                continue;
            }
            let mut body = full();
            body.extend(runtime::dependencies(
                checked,
                names,
                program,
                runtime_targets[&id],
                &typed,
            ));
            body.extend(traits.runtime_dependencies(program, runtime_targets[&id], &task_names));
            let mut body = body.into_iter().map(dependency).collect::<BTreeSet<_>>();
            body.insert(Predicate(id));
            dependencies.insert(Certificate(id), body);
        } else {
            dependencies.insert(Body(id), full().into_iter().map(dependency).collect());
        }
    }
    let invalid_defaults =
        totality::check_mutual_defaults(resolved, checked, names, &traits, diags);
    let mut handled = invalid_defaults.clone();
    let mut failures: BTreeSet<_> = invalid_defaults.into_iter().map(Body).collect();
    let mut completed = failures.clone();
    for invalid in &failures {
        dependencies.remove(invalid);
    }
    let mut source_predicates = BTreeMap::new();
    let requested_equations = opening::requested_equations(resolved, checked);
    if let Some(cache) = cache.as_deref_mut() {
        for definition in &program.logical_definitions {
            cache.observe(definition);
        }
    }
    let mut environment = CheckedLogicEnv::new(program.logical_definitions.clone());
    for asset in asset_representations {
        environment = environment.map(|admitted| {
            let file = checked.sigs.adts[&asset.declaration].file;
            let mut cx = Context::at_file(resolved, checked, names, &traits, file, admitted);
            if let Err(diagnostic) = asset.check_source(&mut cx) {
                diags.push((file, *diagnostic));
            }
            cx.environment
        });
    }
    while !dependencies.is_empty() {
        let ready = dependencies
            .iter()
            .find(|(_, deps)| {
                // A failed prerequisite invalidates a dependent even when
                // another dependency is cyclic. Do not diagnose the same
                // rejected default again as an implementation-witness cycle.
                deps.iter().any(|d| failures.contains(d))
                    || deps.iter().all(|d| completed.contains(d))
            })
            .map(|(part, _)| *part);
        let Some(part) = ready else {
            // Runtime calls use declarations, but a logical body or law must
            // never depend on its own unfinished proof, even through defaults.
            let part = *dependencies.keys().next().unwrap();
            let id = part.id();
            let diagnostic = if dependencies
                .keys()
                .any(|part| traits.tasks[&part.id()].witness_for.is_some())
            {
                codes::logical_cycle(traits.task_span(resolved, checked, id))
            } else {
                codes::not_yet(
                    traits.task_span(resolved, checked, id),
                    "declared here",
                    "this recursive logical definition",
                )
            };
            diags.push((traits.task_file(checked, id), diagnostic));
            handled.extend(dependencies.keys().map(|part| part.id()));
            break;
        };
        let prerequisites = dependencies.remove(&part).unwrap();
        let id = part.id();
        handled.insert(id);
        if prerequisites.iter().any(|d| failures.contains(d)) {
            failures.insert(part);
            completed.insert(part);
            continue;
        }
        let task = &traits.tasks[&id];
        let admitted = match environment {
            Ok(e) => e,
            Err(ref error) => {
                diags.push((
                    traits.task_file(checked, id),
                    codes::core_rejected(traits.task_span(resolved, checked, id), error),
                ));
                handled.extend(dependencies.keys().map(|part| part.id()));
                break;
            }
        };
        if let Some(prop) = task.proposition {
            let item = resolved.world.item(prop);
            let mut cx = Context::at_file(resolved, checked, names, &traits, item.file, admitted);
            let decl = resolved.world.file(item.file).parsed.tree.node(item.node);
            match propositions::declaration(&mut cx, prop, decl) {
                Ok(definitions) => {
                    environment = definitions.into_iter().try_fold(cx.environment, |env, d| {
                        let env = env.with_definition(d.clone())?;
                        if let Some(cache) = cache.as_deref_mut() {
                            cache.observe(&d);
                        }
                        program.logical_definitions.push(d);
                        Ok(env)
                    });
                }
                Err(diagnostic) => {
                    diags.push((item.file, *diagnostic));
                    failures.insert(part);
                    environment = Ok(cx.environment);
                }
            }
            completed.insert(part);
            if let Err(error) = &environment {
                diags.push((item.file, codes::core_rejected(item.name_span, error)));
                handled.extend(dependencies.keys().map(|part| part.id()));
                break;
            }
            continue;
        }
        let cached = task.function.and_then(|function| {
            let cache = cache.as_deref()?;
            let revision = cache.source(checked, function)?;
            let stage = match part {
                Body(_) => "logical-body",
                Predicate(_) => "logical-predicate",
                Certificate(_) => "logical-certificate",
            };
            let runtime = runtime_targets.get(&id).map(|target| {
                let (mut core, scope) = target.data(program);
                if matches!(part, Predicate(_)) {
                    core.body = None;
                }
                (
                    core,
                    scope.parameters,
                    scope.bounds,
                    scope.equalities,
                    scope.rewrites,
                )
            });
            let key = cache.key(revision, &(&task.name, runtime, source_predicates.get(&id)));
            let identities = checked.identities.as_ref()?;
            let signature = &checked.sigs.fns[function.0 as usize];
            let archive = identities.file(signature.file);
            let slot = identities.of(signature.file, signature.node)?;
            Some((stage, key, archive, slot))
        });
        let previous = cached.and_then(|(stage, key, archive, slot)| {
            cache.as_deref_mut()?.read(stage, archive, slot, key)
        });
        let hit = previous.is_some();
        let mut prepared_body = None;
        let (lowered, mut next, source_arity) = if let Some(previous) = previous {
            if let Some(target) = runtime_targets.get(&id) {
                if matches!(part, Predicate(_))
                    && let Some(predicate) = previous.predicate
                {
                    source_predicates.insert(id, predicate);
                }
                target.set_postcondition(program, previous.postcondition);
                if let Some(body) = previous.charter_body {
                    target.definition_mut(program).body = Some(body);
                    prepared_exports.insert(id);
                }
            }
            (
                Ok((previous.definition, previous.level)),
                admitted,
                previous.arity,
            )
        } else if let Some(source) = task.witness_for {
            (Ok(traits.witness_definition(source)), admitted, None)
        } else if let Some(source) = task.default_for {
            (
                Ok(traits.default_definition(resolved, checked, id, source)),
                admitted,
                None,
            )
        } else {
            let fid = task.function.unwrap();
            let f = &checked.sigs.fns[fid.0 as usize];
            let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
            let mut cx = Context::new(
                resolved,
                checked,
                names,
                &traits,
                fid,
                task.default_for,
                admitted,
            );
            let lowered = if f.logic {
                function(&mut cx, decl, task.name.clone())
            } else if let Some(target) = runtime_targets.get(&id) {
                let (mut core, scope) = target.data(program);
                let mut preparation = Ok(());
                let mut exports = false;
                let mut charter_proof_sites = None;
                if matches!(part, Certificate(_)) {
                    core.typed_postcondition = source_predicates.get(&id).cloned();
                    if let Ok(i) = charter_sites.binary_search_by_key(&fid.0, |(id, _)| id.0)
                        && let Some(body) = &mut core.body
                    {
                        let sites = &charter_sites[i].1;
                        let requested =
                            charter::requested_proofs(&cx, sites, proof_sites.get(&fid));
                        // Even without exported charter facts, certificate
                        // replay needs the runtime effects of mixed calls.
                        if !names.deed_steps.contains(&id)
                            && requested.is_empty()
                            && sites.iter().all(|site| site.runtime.is_none())
                        {
                            charter::mask_charter_markers(body, sites);
                        } else {
                            exports = true;
                            let prepared;
                            (cx, prepared) = charter::lower_for_certificate(
                                cx,
                                program,
                                scope.clone(),
                                sites,
                                body,
                                &requested,
                            );
                            preparation = prepared.map(|prepared| {
                                core.deed_contract = prepared.deed_contract;
                                charter_proof_sites = requested.attach_input_sites(
                                    body,
                                    proof_sites.get(&fid),
                                    prepared.parameter_prefix,
                                );
                            });
                            let sources = std::mem::take(&mut cx.charter_proof_sources);
                            cx = Context::new(
                                resolved,
                                checked,
                                names,
                                &traits,
                                fid,
                                task.default_for,
                                cx.environment,
                            );
                            cx.charter_proof_sources = sources;
                        }
                    }
                }
                let result = preparation
                    .and_then(|()| runtime::check_source_structure(resolved, checked, fid))
                    .and_then(|()| {
                        postcondition(
                            &mut cx,
                            decl,
                            &mut core,
                            program,
                            &scope,
                            charter_proof_sites
                                .as_ref()
                                .or_else(|| proof_sites.get(&fid)),
                            matches!(part, Predicate(_)),
                        )
                    })
                    .and_then(|definition| {
                        if matches!(part, Predicate(_)) {
                            source_predicates.insert(
                                id,
                                core.typed_postcondition
                                    .clone()
                                    .expect("checked source predicate"),
                            );
                        }
                        runtime::canonicalize(program, &traits, *target, &mut core, decl)?;
                        Ok(definition)
                    });
                if result.is_ok() {
                    target.set_postcondition(program, core.typed_postcondition);
                    if exports {
                        prepared_body = core.body;
                        target.definition_mut(program).body = prepared_body.clone();
                        prepared_exports.insert(id);
                    }
                }
                result
            } else {
                Err(unsupported(decl, "this typed contract declaration"))
            };
            (
                lowered,
                cx.environment,
                f.logic.then_some(cx.parameters.len()),
            )
        };
        let lowered=lowered.and_then(|d| {
            if let Some(expected)=traits.expected_member_type(id) && expected!=d.0.r#type {
                return Err(Box::new(Diagnostic::new(proverb_types::codes::MISMATCH,
                    "the logical method's signature does not match its trait declaration",
                    traits.task_span(resolved,checked,id),"a different declared signature")
                    .note("parameter names may change; the parameter and result types must retain the trait's structure")
                    .help("use the trait's declared signature, and expose stronger guarantees through a separate ordinary method")));
            }
            Ok(d)
        });
        match lowered {
            Ok(d) => {
                let snapshot = cached.filter(|_| !hit).map(|(stage, key, archive, slot)| {
                    (
                        stage,
                        key,
                        archive,
                        slot,
                        crate::replay::ProofSnapshot {
                            definition: d.0.clone(),
                            level: d.1,
                            arity: source_arity,
                            predicate: matches!(part, Predicate(_))
                                .then(|| source_predicates.get(&id).cloned())
                                .flatten(),
                            postcondition: runtime_targets
                                .get(&id)
                                .and_then(|target| target.postcondition(program)),
                            charter_body: prepared_body,
                        },
                    )
                });
                let proof_opened = task
                    .function
                    .is_some_and(|function| requested_equations.contains(&function));
                let definitions =
                    if let Some(arity) = source_arity.filter(|_| d.1 != 0 || proof_opened) {
                        unfold::result_level(&mut next, &d.0, arity)
                            .and_then(|level| unfold::definition(&d.0, d.1, level, arity))
                    } else {
                        Ok(vec![d.0])
                    };
                environment = definitions.and_then(|definitions| {
                    for definition in definitions {
                        next = next.with_definition(definition.clone())?;
                        if let Some(cache) = cache.as_deref_mut() {
                            cache.observe(&definition);
                        }
                        program.logical_definitions.push(definition);
                    }
                    Ok(next)
                });
                if environment.is_ok()
                    && let Some((stage, key, archive, slot, snapshot)) = snapshot
                    && let Some(cache) = cache.as_deref()
                {
                    cache.write(stage, archive, slot, key, &snapshot);
                }
            }
            Err(d) => {
                environment = Ok(next);
                diags.push((
                    task.function
                        .map(|fid| checked.sigs.fns[fid.0 as usize].file)
                        .unwrap_or(task.file),
                    *d,
                ));
                failures.insert(part);
            }
        }
        completed.insert(part);
        // Diagnose even a failure on the final definition, before handing any
        // candidate certificates to the independent core checker.
        if let Err(error) = &environment {
            diags.push((
                traits.task_file(checked, id),
                codes::core_rejected(traits.task_span(resolved, checked, id), error),
            ));
            handled.extend(dependencies.keys().map(|part| part.id()));
            break;
        }
    }
    // A failed source file exposes no evidence annotation. The partial
    // program remains available for independent diagnostics, while its source
    // errors prevent execution/publication as a checked program.
    if diags.len() != previous_errors {
        program.logical_definitions.truncate(previous_definitions);
        for (target, post) in previous_posts {
            target.set_postcondition(program, post);
        }
        for t in &mut program.generics.traits {
            t.logical_interface = None;
            t.logical_models.clear();
            t.logical_self_snapshot = false;
        }
        for d in &mut program.generics.impls {
            d.logical_witness = None;
        }
        return handled;
    }
    if !names.deed_steps.is_empty()
        && let Ok(environment) = environment
    {
        charter::elaborate(
            resolved,
            checked,
            names,
            &traits,
            environment,
            charter_sites,
            &prepared_exports,
            program,
            diags,
        );
    }
    handled
}
fn annotate_traits(
    traits: &Traits,
    program: &mut proverb_core::Program,
    names: &Names,
    checked: &Checked,
) {
    for (id, interface) in &traits.interfaces {
        if let Some(t) = program
            .generics
            .traits
            .iter_mut()
            .find(|t| t.name == names.items[id])
        {
            t.logical_models = if interface.self_model {
                vec!["Self".into()]
            } else {
                vec![]
            };
            t.logical_interface = Some(interface.ty.clone());
            t.logical_self_snapshot = interface.self_snapshot;
        }
    }
    for imp in &traits.implementations {
        let source = &checked.sigs.impls[imp.source];
        if let Some(d) = program
            .generics
            .impls
            .iter_mut()
            .find(|d| d.name == format!("impl {}:{}", source.file.0, source.node))
        {
            d.logical_witness = Some(c(&traits.tasks[&imp.task].name));
        }
    }
}

fn bind_logical_generic(cx: &mut Context<'_>, generic: Node<'_>, token: Node<'_>) -> Result<()> {
    let bounds = generic.child(K::Bounds).map(children).unwrap_or_default();
    let [bound] = bounds.as_slice() else {
        return Err(unsupported(
            generic,
            "a logical value parameter with multiple bounds",
        ));
    };
    let annotation = bound
        .child(K::PathType)
        .filter(|_| bound.child(K::Question).is_none() && bound.child(K::Bang).is_none())
        .ok_or_else(|| unsupported(*bound, "this logical value parameter type"))?;
    let ty = cx.ty(annotation)?;
    cx.remember_model(token.index(), Some(annotation), None);
    cx.parameters.push((token.index(), ty));
    Ok(())
}

fn signature<'s>(
    cx: &mut Context<'_>,
    decl: Node<'s>,
    bind_traits: bool,
) -> Result<(Node<'s>, Term)> {
    if decl.child(K::Needs).is_some()
        || decl.child(K::Gives).is_some()
        || decl.child(K::WhereClause).is_some()
    {
        return Err(unsupported(decl, "contracts on this pure logical function"));
    }
    if bind_traits
        && cx.self_impl.is_none()
        && cx.checked.sigs.fns[cx.function_id().0 as usize]
            .owner
            .is_none()
        && let Some(tr) = cx.checked.sigs.fns[cx.function_id().0 as usize].trait_owner
        && cx.traits.interfaces.contains_key(&tr)
    {
        cx.bind_default_members(tr);
    }
    for generic in decl.child(K::Generics).map(children).unwrap_or_default() {
        if generic.child(K::Eq).is_some() {
            return Err(unsupported(
                generic,
                "a default on this logical type parameter",
            ));
        }
        let Some(token) = generic.child(K::Ident) else {
            return Err(unsupported(generic, "this logical generic parameter"));
        };
        let f = &cx.checked.sigs.fns[cx.function_id().0 as usize];
        if f.owner.is_none()
            && f.trait_owner.is_none()
            && f.generics
                .iter()
                .any(|p| p.decl == token.index() && p.kind == proverb_types::GenericKind::Logical)
        {
            bind_logical_generic(cx, generic, token)?;
            continue;
        }
        let mut logical = false;
        let mut trait_bounds = vec![];
        let mut copy = false;
        for bound in generic.child(K::Bounds).map(children).unwrap_or_default() {
            let path = bound.child(K::PathType);
            let segments = path.map(children).unwrap_or_default();
            let name = segments.last().and_then(|s| s.child(K::Ident));
            let def = name.and_then(|t| resolved_at(cx.resolved, cx.file, t.index()));
            let builtin = match def {
                Some(Def::Builtin(i)) => Some(proverb_resolve::names::BUILTIN[i as usize].0),
                Some(Def::Planned(i)) => Some(proverb_resolve::names::PLANNED[i as usize].0),
                _ => None,
            };
            if builtin == Some("Discard")
                && path.is_none_or(|p| p.child(K::ValueArgs).is_none())
                && bound.child(K::Question).is_some()
                && bound.child(K::Bang).is_none()
                && segments
                    .iter()
                    .all(|s| s.child(K::GenericArgs).is_none() && s.child(K::ValueArgs).is_none())
            {
                continue;
            }
            if bound.child(K::Question).is_some()
                || bound.child(K::Bang).is_some()
                || path.is_some_and(|p| p.child(K::ValueArgs).is_some())
                || segments
                    .iter()
                    .any(|s| s.child(K::GenericArgs).is_some() || s.child(K::ValueArgs).is_some())
            {
                return Err(unsupported(bound, "this logical generic requirement"));
            }
            match builtin {
                Some("Logical") => logical = true,
                Some("Copy") => copy = true,
                Some("Discard") => {}
                _ => match def {
                    Some(Def::Item(tr)) if bind_traits => {
                        let tr = crate::source_std::logical_bound(cx.resolved, cx.checked, tr);
                        if !cx.traits.interfaces.contains_key(&tr) {
                            return Err(unsupported(bound, "this logical generic requirement"));
                        }
                        trait_bounds.push(tr)
                    }
                    _ => return Err(unsupported(bound, "this logical generic requirement")),
                },
            }
        }
        if !logical && generic.kind() == K::GenericParam {
            if parameter_model(cx.resolved, cx.checked, cx.file, decl, token.index())
                || trait_bounds
                    .iter()
                    .any(|tr| cx.traits.interfaces[tr].self_model)
            {
                cx.bind_model(Receiver::Local(token.index()));
            }
            for tr in trait_bounds {
                cx.bind_witness(Receiver::Local(token.index()), tr, generic)?;
            }
            continue;
        }
        if trait_bounds.iter().any(|tr| {
            !cx.resolved.world.is_std_item(*tr, "perm", "Fungible")
                && Some(*tr) != cx.resolved.world.lang_item("logic.partial_equiv")
        }) {
            return Err(unsupported(
                generic,
                "a logical carrier with trait evidence",
            ));
        }
        // A kernel type contains pure logical values, never linear charter
        // permissions. Do not erase the distinction for a possibly-charter
        // type parameter; that requires the permission-step integration.
        if generic.kind() != K::GenericParam || !logical || !copy {
            return Err(unsupported(
                generic,
                "a pure logical type parameter without Logical and Copy bounds",
            ));
        }
        let position = cx.parameters.len();
        cx.parameters.push((token.index(), Term::Sort { level: 1 }));
        if !trait_bounds.is_empty() {
            let receiver = Receiver::Local(token.index());
            cx.runtime_models.push((receiver.clone(), position));
            for tr in trait_bounds {
                cx.bind_witness(receiver.clone(), tr, generic)?;
            }
        }
    }
    for param in decl.child(K::Params).map(children).unwrap_or_default() {
        if param.kind() != K::Param {
            return Err(unsupported(param, "this logical parameter"));
        }
        let token = param
            .child(K::Ident)
            .ok_or_else(|| unsupported(param, "this logical parameter"))?;
        let annotation = cx.logical_parameter_annotation(one(param)?);
        let ty = cx.ty(annotation)?;
        cx.remember_model(token.index(), Some(annotation), None);
        cx.parameters.push((token.index(), ty));
    }
    let result = decl
        .child(K::Ret)
        .ok_or_else(|| unsupported(decl, "a logical function without a result type"))?;
    let result = one(result)?;
    let ty = cx.ty(result)?;
    Ok((result, ty))
}

fn function(cx: &mut Context<'_>, decl: Node<'_>, name: String) -> Result<(Definition, u32)> {
    totality::check_default(cx, decl)?;
    cx.traits.bind_implementation(cx, decl)?;
    let (result, ty) = signature(cx, decl, true)?;
    let body = decl
        .child(K::Block)
        .ok_or_else(|| unsupported(decl, "a bodyless logical declaration"))?;
    let value = cx.logical_block(body, &ty, result)?;
    let type_ = cx.close(ty, false);
    let sort = cx
        .environment
        .infer(type_.clone())
        .map_err(|_| cx.mismatch(result))?;
    let Term::Sort { level } = sort.type_() else {
        return Err(cx.mismatch(result));
    };
    Ok((
        Definition {
            name,
            r#type: type_,
            value: cx.close(value, true),
            opaque_body: true,
        },
        *level,
    ))
}

pub(super) fn has_proof_item(clause: Node<'_>) -> bool {
    clause
        .children()
        .any(|item| item.child(K::ProofType).is_some())
}

fn contract_proposition(
    cx: &mut Context<'_>,
    clause: Node<'_>,
    record_proofs: &BTreeSet<u32>,
) -> Result<Term> {
    let mut propositions = Vec::new();
    let function = cx.function_id();
    let signature = &cx.checked.sigs.fns[function.0 as usize];
    for item in children(clause) {
        if record_proofs.contains(&item.index()) {
            continue;
        }
        if item.child(K::If).is_some() {
            return Err(unsupported(item, "a conditional typed contract"));
        }
        if (clause.kind() == K::Needs
            && (proverb_types::items::unit_need(item).is_some()
                || signature
                    .record_needs
                    .iter()
                    .any(|need| need.node == item.index())))
            || crate::permissions::permission_contract_item(
                cx.resolved,
                cx.file,
                clause.kind(),
                item,
            )
            || cx.names.deed_steps.contains(&function.0)
                && charter::deed_need(cx.resolved, cx.file, item)
        {
            continue;
        }
        let proof = item
            .child(K::ProofType)
            .ok_or_else(|| unsupported(item, "a permission in this typed contract"))?;
        propositions.push(cx.ty(proof)?);
    }
    let proposition = propositions
        .into_iter()
        .reduce(|a, b| apps(c("And"), [a, b]))
        .unwrap_or_else(|| c("True"));
    if !cx.check(proposition.clone(), Term::Sort { level: 0 }) {
        return Err(cx.mismatch(clause));
    }
    Ok(proposition)
}

fn postcondition(
    cx: &mut Context<'_>,
    decl: Node<'_>,
    core: &mut proverb_core::FnDecl,
    program: &proverb_core::Program,
    scope: &proverb_core::generics::environment::Scope,
    proof_sites: Option<&crate::lower::ProofSites>,
    declaration_only: bool,
) -> Result<(Definition, u32)> {
    use proverb_core::{Ty, TypedPostcondition};
    let f = &cx.checked.sigs.fns[cx.function_id().0 as usize];
    let generic = &scope.parameters;
    let bounds = &scope.bounds;
    let type_parameters = || {
        f.generics
            .iter()
            .filter(|source| source.kind == proverb_types::items::GenericKind::Type)
    };
    for source in type_parameters() {
        let receiver = if f.trait_owner.is_some() && source.name == "Self" {
            Receiver::SelfType
        } else {
            Receiver::Local(source.decl)
        };
        cx.runtime_models.push((receiver, cx.parameters.len()));
        cx.parameters.push((u32::MAX, Term::Sort { level: 1 }));
    }
    let mut evidence = vec![];
    for bound in bounds {
        let Some(tr) = cx
            .traits
            .interfaces
            .keys()
            .find(|id| cx.names.items[*id] == bound.name)
        else {
            continue;
        };
        if evidence.contains(bound) {
            continue;
        }
        let Ty::Param(parameter) = &bound.receiver else {
            return Err(unsupported(
                decl,
                "this concrete logical bound in a runtime certificate",
            ));
        };
        if !bound.types.is_empty() || !bound.indices.is_empty() {
            return Err(unsupported(
                decl,
                "this parameterized logical bound in a runtime certificate",
            ));
        }
        let position = generic
            .iter()
            .position(|p| &p.name == parameter)
            .ok_or_else(|| unsupported(decl, "this logical bound's runtime model"))?;
        let source = type_parameters()
            .nth(position)
            .ok_or_else(|| unsupported(decl, "this generic evidence parameter"))?;
        let receiver = if f.trait_owner.is_some() && source.name == "Self" {
            Receiver::SelfType
        } else {
            Receiver::Local(source.decl)
        };
        cx.bind_witness(receiver, *tr, decl)?;
        evidence.push(bound.clone());
    }
    let models_in_scope = |count: usize| {
        generic
            .iter()
            .enumerate()
            .map(|(position, p)| {
                (
                    p.name.clone(),
                    Term::Bound {
                        index: (count - 1 - position) as u32,
                    },
                )
            })
            .collect()
    };
    let model = |ty: &Ty, count: usize| {
        proverb_core::runtime_model::model_type(
            Some(&cx.traits.model_program),
            &models_in_scope(count),
            ty,
        )
        .ok()
    };
    let deed_function = cx.names.deed_steps.contains(&cx.function_id().0);
    let tree = &cx.resolved.world.file(f.file).parsed.tree;
    let unit_needs = f.unit_needs.iter().map(|need| {
        tree.node(need.node)
            .child(K::Ident)
            .map_or(u32::MAX, |name| name.index())
    });
    let source_parameters = f
        .receiver
        .iter()
        .map(|(_, decl)| *decl)
        .chain(
            f.params
                .iter()
                .filter(|p| {
                    p.proof_type.is_none()
                        && (!deed_function
                            || charter::runtime_parameter(cx.resolved, cx.checked, f, p.ty))
                })
                .map(|p| p.decl),
        )
        .chain(unit_needs);
    if source_parameters.clone().count() != core.params.len() {
        return Err(unsupported(decl, "this runtime parameter telescope"));
    }
    for (source, parameter) in source_parameters.clone().zip(&core.params) {
        let ty = model(&parameter.ty, cx.parameters.len())
            .ok_or_else(|| unsupported(decl, "this runtime snapshot type"))?;
        cx.parameters.push((source, ty));
    }
    let gives = decl.child(K::Gives).unwrap_or(decl);
    let mut post = if declaration_only {
        let ledger_proofs = charter::ledger_proof_requirements(cx.resolved, f, decl);
        let mut requirements = Vec::new();
        if !deed_function {
            for proof in f.params.iter().filter_map(|p| p.proof_type) {
                let proof = cx.resolved.world.file(f.file).parsed.tree.node(proof);
                requirements.push(cx.ty(proof)?);
            }
        }
        if let Some(needs) = decl.child(K::Needs) {
            let proposition = contract_proposition(cx, needs, &ledger_proofs)?;
            if needs.children().any(|entry| {
                entry.child(K::ProofType).is_some() && !ledger_proofs.contains(&entry.index())
            }) {
                requirements.push(proposition);
            }
        }
        let requirement = requirements
            .into_iter()
            .reduce(|a, b| apps(c("And"), [a, b]))
            .map(|proposition| cx.close(proposition, true));
        let entry_count = cx.parameters.len();
        for (source, parameter) in source_parameters.zip(&core.params) {
            if parameter.mode == proverb_core::Mode::Mut {
                let ty = model(&parameter.ty, cx.parameters.len())
                    .ok_or_else(|| unsupported(decl, "this mutable parameter's final model"))?;
                cx.final_parameters.push((source, cx.parameters.len()));
                cx.parameters.push((u32::MAX, ty));
            }
        }
        let result = decl
            .child(K::Ret)
            .and_then(|n| n.child(K::NamedRet))
            .map(children)
            .unwrap_or_default();
        let result = if deed_function && !result.is_empty() {
            let shape = charter::runtime_result(cx.resolved, cx.checked, f)?;
            shape
                .data
                .and_then(|(position, _)| result[position].child(K::Ident))
        } else {
            match result.as_slice() {
                [result] => Some(
                    result
                        .child(K::Ident)
                        .ok_or_else(|| unsupported(*result, "this result binder"))?,
                ),
                [] => None,
                _ => {
                    return Err(unsupported(
                        decl,
                        "a typed postcondition without one named result",
                    ));
                }
            }
        };
        let result_ty = model(&core.ret, cx.parameters.len())
            .ok_or_else(|| unsupported(result.unwrap_or(decl), "this runtime result snapshot"))?;
        cx.parameters
            .push((result.map_or(u32::MAX, |n| n.index()), result_ty));
        if core.ret_mode == proverb_core::Mode::Mut {
            let ty = model(&core.ret, cx.parameters.len())
                .ok_or_else(|| unsupported(decl, "this accessor's final result snapshot"))?;
            if let Some(name) = result {
                cx.final_parameters
                    .push((name.index(), cx.parameters.len()));
            }
            cx.parameters.push((u32::MAX, ty));
        }
        let proposition = match decl.child(K::Gives) {
            Some(clause) => contract_proposition(cx, clause, &ledger_proofs)?,
            None => c("True"),
        };
        let condition = cx.close(proposition, true);
        cx.parameters.truncate(entry_count);
        cx.final_parameters.clear();
        TypedPostcondition {
            entry_range_parameters: core
                .params
                .iter()
                .enumerate()
                .filter_map(|(i, parameter)| {
                    matches!(parameter.ty, Ty::Int(_) | Ty::SInt(_) | Ty::TargetInt(..))
                        .then_some(i as u32)
                })
                .collect(),
            entry_range_fields: core
                .params
                .iter()
                .enumerate()
                .flat_map(|(i, parameter)| {
                    proverb_core::runtime_model::record_integer_fields(
                        &cx.traits.model_program,
                        &parameter.ty,
                    )
                    .into_iter()
                    .map(move |path| (i as u32, path))
                })
                .collect(),
            requirement,
            proof_arguments: None,
            evidence,
            models: generic.iter().map(|p| Ty::Param(p.name.clone())).collect(),
            condition,
            proof: c("True.intro"),
        }
    } else {
        // The declaration task already checked this exact source predicate.
        // Keep its own telescope for the body proof; canonicalize subsequently
        // adapts the proof to the trait's public model/evidence telescope.
        core.typed_postcondition.clone().ok_or_else(|| {
            unsupported(decl, "a runtime certificate without its checked predicate")
        })?
    };
    if declaration_only {
        runtime::trim_unused_models(&mut post);
        let type_ = cx
            .environment
            .infer(post.condition.clone())
            .map_err(|_| cx.mismatch(gives))?
            .type_()
            .clone();
        let sort = cx
            .environment
            .infer(type_.clone())
            .map_err(|_| cx.mismatch(gives))?;
        let Term::Sort { level } = sort.type_() else {
            return Err(cx.mismatch(gives));
        };
        let definition = Definition {
            name: format!("$source predicate {}", cx.function_id().0),
            r#type: type_,
            value: post.condition.clone(),
            opaque_body: false,
        };
        core.typed_postcondition = Some(post);
        return Ok((definition, *level));
    }
    if let Some(range) = proverb_core::typed_postcondition::entry_range_premise(
        Some(program),
        &models_in_scope(cx.parameters.len()),
        &core.params,
        &post,
    )
    .map_err(|e| Box::new(codes::core_rejected(decl.span(), &e)))?
    {
        cx.parameters.push((u32::MAX, range));
    }
    let (_, goal) =
        proverb_core::typed_postcondition::obligation_in(program, core, &post, generic, bounds)
            .map_err(|_| unsupported(decl, "this runtime body in a typed postcondition"))?;
    let proof = if let Some(sites) = proof_sites.filter(|sites| !sites.events.is_empty()) {
        let points = sites
            .events
            .iter()
            .map(|(at, _)| at.clone())
            .collect::<Vec<_>>();
        if core
            .body
            .as_ref()
            .is_some_and(proverb_core::typed_postcondition::loops::contains_loop)
        {
            let points = points
                .into_iter()
                .collect::<std::collections::BTreeSet<_>>()
                .into_iter()
                .collect::<Vec<_>>();
            let plan = proverb_core::typed_postcondition::loops::trace::derive(
                program,
                core,
                &post,
                generic,
                bounds,
                Some(&points),
            )
            .map_err(|e| Box::new(codes::core_rejected(decl.span(), &e)))?;
            if plan
                .erased()
                .map_err(|e| Box::new(codes::core_rejected(decl.span(), &e)))?
                != goal
            {
                return Err(Box::new(codes::core_rejected(
                    decl.span(),
                    "loop proof plan differs from the independently derived obligation",
                )));
            }
            control_sequence::prove_loops(
                cx,
                &plan,
                sites,
                gives,
                decl.child(K::Block).unwrap_or(decl),
            )?
        } else {
            let plan = proverb_core::typed_postcondition::control::derive(
                program, core, &post, generic, bounds, &points,
            )
            .map_err(|_| unsupported(decl, "this runtime control flow around proof statements"))?;
            if plan.goal != goal {
                return Err(Box::new(codes::core_rejected(
                    decl.span(),
                    "source proof plan disagrees with the independently derived obligation",
                )));
            }
            control_sequence::prove(
                cx,
                &plan,
                sites,
                gives,
                decl.child(K::Block).unwrap_or(decl),
            )?
        }
    } else {
        let mut body_goal = &goal;
        for _ in &cx.parameters {
            let Term::Pi { body, .. } = body_goal else {
                return Err(cx.mismatch(gives));
            };
            body_goal = body;
        }
        cx.proof(body_goal).ok_or_else(|| {
            Box::new(codes::postcondition_proof(
                gives.span(),
                gives.text(cx.text),
                decl.child(K::Block).unwrap_or(decl).span(),
            ))
        })?
    };
    let name = if f.owner.is_some() || f.trait_owner.is_some() {
        format!("$source postcondition member {}", cx.function_id().0)
    } else {
        format!("$source postcondition {}", core.name)
    };
    let mut definition = Definition {
        name: name.clone(),
        r#type: goal,
        value: cx.close(proof, true),
        opaque_body: false,
    };
    post.proof = c(&name);
    runtime::trim_certificate_models(&mut post, &mut definition);
    core.typed_postcondition = Some(post);
    Ok((definition, 0))
}
