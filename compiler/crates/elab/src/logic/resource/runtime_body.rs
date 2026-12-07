//! Place erased resource steps in the lowered runtime control flow.

use super::*;
use crate::lower::ResourceSnapshot;
use proverb_core::typed_postcondition::join;
use proverb_syntax::Tree;
use std::rc::Rc;

/// Source certificates describe the runtime effects. The final ledger pass
/// replaces each private marker with a checked resource action at that slot.
pub(crate) fn mask_resource_markers(body: &mut Stmt, sites: &[ResourceSite]) {
    fn mask(body: &mut Stmt, names: &std::collections::BTreeSet<&str>) {
        match body {
            Stmt::Block(code) => code.iter_mut().for_each(|stmt| mask(stmt, names)),
            Stmt::Ite(_, yes, no) => {
                mask(yes, names);
                mask(no, names);
            }
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                arms.iter_mut().for_each(|arm| mask(&mut arm.body, names));
            }
            Stmt::Loop(_, code) => mask(code, names),
            Stmt::Var(name, Ty::Unit) if names.contains(name.as_str()) => *body = Stmt::Skip,
            _ => {}
        }
    }
    let names = sites.iter().map(|site| site.marker.as_str()).collect();
    mask(body, &names);
}

/// Attach the source event to the actual primitive. Lowering may put scalar
/// observations before it inside the original resource call's statement slot.
pub(super) fn attach_input_sites(body: &Stmt, sites: &mut crate::lower::ProofSites) {
    use crate::lower::ProofEvent;
    use proverb_core::typed_postcondition::control::{Boundary, Phase};
    use std::cmp::Ordering;

    fn visit(stmt: &Stmt, path: &mut Vec<usize>, events: &mut Vec<(Boundary, ProofEvent)>) {
        let mut child = |index, stmt| {
            path.push(index);
            visit(stmt, path, events);
            path.pop();
        };
        match stmt {
            Stmt::Block(code) => {
                for (index, stmt) in code.iter().enumerate() {
                    child(index, stmt);
                }
            }
            Stmt::Ite(_, yes, no) => {
                child(0, yes);
                child(1, no);
            }
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                for (index, arm) in arms.iter().enumerate() {
                    child(index, &arm.body);
                }
            }
            Stmt::Loop(_, body) => child(0, body),
            Stmt::TokenStep(step) => {
                if let Some((source, _)) = step.required_proof() {
                    let node = source.parse().expect("source resource operand index");
                    events.push((
                        Boundary {
                            path: path.clone(),
                            phase: Phase::Before,
                        },
                        ProofEvent::ResourceRequirement(node),
                    ));
                }
            }
            _ => {}
        }
    }

    fn order(left: &Boundary, right: &Boundary) -> Ordering {
        if left.path == right.path {
            left.phase.cmp(&right.phase)
        } else if right.path.starts_with(&left.path) {
            match left.phase {
                Phase::Before => Ordering::Less,
                Phase::After => Ordering::Greater,
            }
        } else if left.path.starts_with(&right.path) {
            order(right, left).reverse()
        } else {
            left.path.cmp(&right.path)
        }
    }

    visit(body, &mut vec![], &mut sites.events);
    // Keep the original order of source declarations at a shared boundary.
    sites
        .events
        .sort_by(|(left, _), (right, _)| order(left, right));
}

pub(super) fn lower(
    cx: &mut Context<'_>,
    calls: &Calls<'_>,
    tree: &Tree,
    sites: &[ResourceSite],
    body: &mut Stmt,
    bridges: &ProofBridges,
    entry: Option<&Header>,
) -> Result<usize> {
    if let Some(entry) = entry {
        cx.parameters.clone_from(&entry.parameters);
        cx.witness_parameters.clone_from(&entry.witness_parameters);
        cx.runtime_models.clone_from(&entry.runtime_models);
        cx.model_values.clone_from(&entry.model_values);
    }
    let mut parameter_storage = Vec::new();
    let mut records = record::Records::default();
    if let Some(entry) = entry {
        for p in &entry.record_parameters {
            if p.layout.mode == Mode::Val {
                parameter_storage.extend(p.layout.store(p.binding, cx.parameters.len()));
            }
            records.insert(p.binding, p.layout.clone());
        }
    }
    let mut tokens = entry.map(|entry| entry.tokens.clone()).unwrap_or_default();
    if entry.is_some_and(|entry| entry.contract_gives != 0)
        || has_implicit_token_call(cx, calls, tree, sites)
    {
        tokens.live = Some(
            entry
                .and_then(|entry| entry.declaration.definition.token_contract.as_ref())
                .into_iter()
                .flat_map(|contract| &contract.needs)
                .map(|p| {
                    (
                        p.name.clone(),
                        ScopedToken {
                            mode: p.mode,
                            scope: None,
                        },
                    )
                })
                .collect(),
        );
    }
    let mut lowering = Body {
        cx,
        calls,
        tree,
        sites: sites
            .iter()
            .map(|site| (site.marker.as_str(), site))
            .collect(),
        lexical: vec![],
        tokens,
        loops: Vec::new(),
        records,
        field_loans: BTreeMap::new(),
        entry,
        bridges,
        captures: BTreeMap::new(),
        used_captures: BTreeSet::new(),
    };
    for statement in &parameter_storage {
        lowering.track_live_tokens(statement);
    }
    lowering.visit(body)?;
    if !lowering.sites.is_empty() {
        return Err(lowering.lost_position());
    }
    if !bridges.is_empty() && sites.iter().any(|site| !site.snapshots.is_empty()) {
        discard_unused_captures(body, &lowering.used_captures);
    }
    let prefix = parameter_storage.len();
    if prefix != 0 {
        parameter_storage.push(std::mem::replace(body, Stmt::Skip));
        *body = Stmt::Block(parameter_storage);
    }
    Ok(prefix)
}

fn has_implicit_token_call(
    cx: &Context<'_>,
    calls: &Calls<'_>,
    tree: &Tree,
    sites: &[ResourceSite],
) -> bool {
    let Some(body) = cx.checked.bodies[cx.function_id().0 as usize].as_ref() else {
        return false;
    };
    sites.iter().any(|site| {
        let node = tree.node(site.source);
        let call = match node.kind() {
            K::CallExpr => Some(node),
            K::ExprStmt | K::LetStmt => node.child(K::CallExpr),
            _ => None,
        };
        call.and_then(|call| body.calls.get(&call.index()))
            .and_then(|target| calls.headers.get(&target.function.0))
            .is_some_and(|header| !header.explicit_needs.is_empty())
    })
}

struct Body<'a, 'source> {
    cx: &'a mut Context<'source>,
    calls: &'a Calls<'a>,
    tree: &'a Tree,
    sites: BTreeMap<&'a str, &'a ResourceSite>,
    lexical: Vec<(u32, usize, usize)>,
    tokens: Bindings,
    loops: Vec<OwnedLoop>,
    records: record::Records,
    field_loans: BTreeMap<u32, String>,
    entry: Option<&'a Header>,
    bridges: &'a ProofBridges,
    captures: BTreeMap<usize, String>,
    used_captures: BTreeSet<String>,
}

struct OwnedLoop {
    label: String,
    entry: LiveTokens,
    exits: Option<LiveTokens>,
}

fn discard_unused_captures(body: &mut Stmt, used: &BTreeSet<String>) {
    match body {
        Stmt::Block(code) => code
            .iter_mut()
            .for_each(|statement| discard_unused_captures(statement, used)),
        Stmt::Ite(_, yes, no) => {
            discard_unused_captures(yes, used);
            discard_unused_captures(no, used);
        }
        Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
            for arm in arms {
                discard_unused_captures(&mut arm.body, used);
            }
        }
        Stmt::Loop(_, code) => discard_unused_captures(code, used),
        Stmt::TokenStep(step) => {
            if let TokenStep::CaptureSnapshot(place, ty, name) = step.as_ref()
                && !used.contains(name)
            {
                **step = TokenStep::Snapshot(place.clone(), ty.clone());
            }
        }
        _ => {}
    }
}

fn record_required_captures(action: &Stmt, used: &mut BTreeSet<String>) {
    match action {
        Stmt::Block(steps) => {
            for step in steps {
                record_required_captures(step, used);
            }
        }
        Stmt::TokenStep(step) => {
            if let Some((_, TokenProof::Captured { captures, .. })) = step.required_proof() {
                used.extend(captures.iter().cloned());
            }
        }
        _ => {}
    }
}

pub(super) fn proof_predicate(
    parameters: &[(u32, Term)],
    witnesses: usize,
    captures: &BTreeMap<usize, String>,
    domain: &Term,
    source: Node<'_>,
) -> Result<TokenProof> {
    let depth = parameters.len();
    let close_witnesses = |body| {
        parameters[..witnesses]
            .iter()
            .rev()
            .fold(body, |body, (_, ty)| lam(ty.clone(), body))
    };
    if let Ok(body) = join::lower(domain, depth - witnesses) {
        return Ok(TokenProof::Closed(close_witnesses(body)));
    }

    let mut positions = BTreeSet::new();
    let mut pending = free_parameters(domain, depth);
    while let Some(position) = pending.pop_last() {
        if captures.contains_key(&position) && positions.insert(position) {
            pending.extend(free_parameters(&parameters[position].1, position));
        }
    }
    let positions: Vec<_> = positions.into_iter().collect();
    let project = |domain: &Term, depth: usize, positions: &[usize]| {
        let mut images = vec![Term::Bound { index: 0 }; depth];
        let count = witnesses + positions.len();
        for (target, source) in (0..witnesses).chain(positions.iter().copied()).enumerate() {
            images[source] = Term::Bound {
                index: (count - target) as u32,
            };
        }
        // A removed slot maps to the extra binder. Removing that binder
        // rejects domains that still refer to an unshared ledger value.
        join::substitute(&images, domain)
            .and_then(|term| join::lower(&term, 1))
            .map_err(|_| {
                unsupported(
                    source,
                    "an exported logical result that depends on an unshared resource-local value",
                )
            })
    };
    let mut body = project(domain, depth, &positions)?;
    for (index, &position) in positions.iter().enumerate().rev() {
        body = lam(
            project(&parameters[position].1, position, &positions[..index])?,
            body,
        );
    }
    Ok(TokenProof::Captured {
        predicate: close_witnesses(body),
        captures: positions
            .iter()
            .map(|position| captures[position].clone())
            .collect(),
    })
}

fn free_parameters(term: &Term, depth: usize) -> BTreeSet<usize> {
    let mut positions = BTreeSet::new();
    let mut pending = vec![(term, 0)];
    while let Some((term, entered)) = pending.pop() {
        match term {
            Term::Bound { index } if *index >= entered => {
                let free = (*index - entered) as usize;
                if let Some(position) = depth.checked_sub(free + 1) {
                    positions.insert(position);
                }
            }
            Term::App { r#fn, arg } => {
                pending.extend([(r#fn.as_ref(), entered), (arg.as_ref(), entered)])
            }
            Term::Lam { domain, body } | Term::Pi { domain, body } => {
                pending.extend([(domain.as_ref(), entered), (body.as_ref(), entered + 1)])
            }
            Term::LetE {
                r#type,
                value,
                body,
            } => pending.extend([
                (r#type.as_ref(), entered),
                (value.as_ref(), entered),
                (body.as_ref(), entered + 1),
            ]),
            _ => {}
        }
    }
    positions
}

impl Body<'_, '_> {
    fn function(&self) -> Node<'_> {
        let signature = &self.cx.checked.sigs.fns[self.cx.function_id().0 as usize];
        self.tree.node(signature.node)
    }

    fn track_live_tokens(&mut self, stmt: &Stmt) {
        use proverb_core::TokenRecordStep;

        let scope = self.lexical.last().map(|(scope, _, _)| *scope);
        let Some(live) = &mut self.tokens.live else {
            return;
        };
        let owned = ScopedToken {
            mode: Mode::Val,
            scope,
        };
        let step = match stmt {
            Stmt::Block(steps) => {
                for step in steps {
                    self.track_live_tokens(step);
                }
                return;
            }
            Stmt::TokenStep(step) => step.as_ref(),
            _ => return,
        };
        let (call, arguments, results) = match step {
            TokenStep::Create(_, _, _, _, result)
            | TokenStep::Record(TokenRecordStep::Take(_, _, result)) => {
                live.insert(result.clone(), owned);
                return;
            }
            TokenStep::Record(TokenRecordStep::Borrow(_, _, result)) => {
                live.insert(
                    result.clone(),
                    ScopedToken {
                        mode: Mode::Shr,
                        scope,
                    },
                );
                return;
            }
            TokenStep::Record(
                TokenRecordStep::Put(_, _, input) | TokenRecordStep::Release(input),
            ) => {
                live.remove(input);
                return;
            }
            TokenStep::Transfer(input, _, result) | TokenStep::Update(input, _, _, result) => {
                if live.remove(input).is_some() {
                    live.insert(result.clone(), owned);
                }
                return;
            }
            TokenStep::Split(input, _, _, first, second) => {
                if live.remove(input).is_some() {
                    live.insert(first.clone(), owned);
                    live.insert(second.clone(), owned);
                }
                return;
            }
            TokenStep::Join(first, second, result) => {
                let first = live.remove(first);
                let second = live.remove(second);
                if first.is_some() && second.is_some() {
                    live.insert(result.clone(), owned);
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
            ) => (name, arguments, results),
            _ => return,
        };
        for argument in arguments {
            if let LArg::Own(token) = argument {
                live.remove(token);
            }
        }
        if let Some(contract) = self.calls.headers.values().find_map(|header| {
            let definition = &header.declaration.definition;
            (definition.name == *call)
                .then_some(definition.token_contract.as_ref())
                .flatten()
        }) {
            for name in results.iter().rev().take(contract.gives.len()) {
                live.insert(name.clone(), owned);
            }
        }
    }

    fn append_contract_outputs(
        &mut self,
        at: Node<'_>,
        logical: &[Term],
        names: &mut Vec<String>,
    ) -> Result<()> {
        let (Some(entry), Some(live)) = (self.entry, &self.tokens.live) else {
            return Ok(());
        };
        let contract = entry
            .declaration
            .definition
            .token_contract
            .as_ref()
            .unwrap();
        let depth = self.cx.parameters.len();
        let images = (0..entry.parameters.len())
            .map(|slot| Term::Bound {
                index: (depth - 1 - slot) as u32,
            })
            .chain(logical.iter().cloned())
            .collect::<Vec<_>>();
        for expected in &contract.gives[contract.gives.len() - entry.contract_gives..] {
            let expected = record::instantiate_token_type(self.cx, at, expected, &images)?;
            let mut found = None;
            for token in self.tokens.all() {
                if live
                    .get(&token.name)
                    .is_some_and(|binding| binding.mode == Mode::Val)
                    && !names.contains(&token.name)
                    && token.matches(self.cx, at, &expected)
                {
                    if found.is_some_and(|previous| previous != &token.name) {
                        return Err(Box::new(Diagnostic::new(
                            codes::PERMISSION_NOT_IN_SCOPE,
                            "more than one live token matches a returned permission",
                            at.span(),
                            "the permission to give must be unique",
                        )));
                    }
                    found = Some(&token.name);
                }
            }
            let Some(found) = found else {
                return Err(Box::new(Diagnostic::new(
                    codes::PERMISSION_NOT_IN_SCOPE,
                    "this return needs a live owned token",
                    at.span(),
                    "no available token matches the declared permission",
                )));
            };
            names.push(found.clone());
        }
        Ok(())
    }

    fn lost_position(&self) -> Box<Diagnostic> {
        Box::new(codes::core_rejected(
            self.cx.scope().expect("runtime source function").name_span,
            "token call lost its source position",
        ))
    }

    fn snapshot(&mut self, snapshot: &ResourceSnapshot, binding: u32) -> Result<Stmt> {
        let domain = proverb_core::runtime_model::scalar_snapshot(&snapshot.ty)
            .map_err(|_| self.lost_position())?;
        let place = snapshot.local.clone();
        let ty = snapshot.ty.clone();
        let position = self.cx.parameters.len();
        self.cx.parameters.push((binding, domain));
        let operation = if self.bridges.is_empty() {
            TokenStep::Snapshot(place, ty)
        } else {
            let name = format!("$resource snapshot {}", snapshot.source);
            self.captures.insert(position, name.clone());
            if self.bridges.loop_snapshots.contains(&binding) {
                self.used_captures.insert(name.clone());
            }
            TokenStep::CaptureSnapshot(place, ty, name)
        };
        Ok(Stmt::TokenStep(Box::new(operation)))
    }

    fn export_call_results(&mut self, start: usize, source: Node<'_>) -> Result<Vec<Stmt>> {
        let mut exports = Vec::new();
        let depth = self.cx.parameters.len();
        let requested: BTreeSet<_> = (start..depth)
            .filter(|&position| {
                self.bridges
                    .outputs
                    .contains(&self.cx.parameters[position].0)
            })
            .collect();
        let mut pending = requested.clone();
        let mut dependencies = BTreeSet::new();
        while let Some(position) = pending.pop_last() {
            for dependency in free_parameters(&self.cx.parameters[position].1, position) {
                if dependency >= start && dependencies.insert(dependency) {
                    pending.insert(dependency);
                }
            }
        }
        for position in requested.union(&dependencies).copied() {
            let (binding, domain) = &self.cx.parameters[position];
            let binding = *binding;
            let lifted = traits::shifted(domain, (depth - position) as u32, 0);
            let is_proof = self.cx.check(lifted, Term::Sort { level: 0 });
            let predicate = proof_predicate(
                &self.cx.parameters[..position],
                self.calls.witness_depth,
                &self.captures,
                &self.cx.parameters[position].1,
                source,
            )?;
            if let TokenProof::Captured { captures, .. } = &predicate {
                self.used_captures.extend(captures.iter().cloned());
            }
            let name = format!("$resource exported result {} {position}", source.index());
            if binding != u32::MAX {
                self.cx.resource_proof_sources.insert(name.clone(), binding);
            }
            let index = depth - position - 1;
            let operation = if is_proof && !dependencies.contains(&position) {
                TokenStep::ExportProof(
                    name,
                    Term::Bound {
                        index: index as u32,
                    },
                    predicate,
                )
            } else {
                self.captures.insert(position, name.clone());
                TokenStep::ExportValue(name, index, predicate)
            };
            exports.push(Stmt::TokenStep(Box::new(operation)));
        }
        Ok(exports)
    }

    fn visit(&mut self, stmt: &mut Stmt) -> Result<bool> {
        if self.sites.is_empty() && self.tokens.live.is_none() {
            return Ok(true);
        }
        match stmt {
            Stmt::Block(statements) => {
                for stmt in statements {
                    if !self.visit(stmt)? && self.tokens.live.is_some() {
                        return Ok(false);
                    }
                }
            }
            Stmt::Ite(_, yes, no) => return self.visit_case([yes.as_mut(), no.as_mut()]),
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                return self.visit_case(arms.iter_mut().map(|arm| &mut arm.body));
            }
            Stmt::Loop(label, body) => return self.visit_loop(label, body),
            Stmt::Brk(label) => {
                self.loop_edge(label, false)?;
                return Ok(false);
            }
            Stmt::Cont(label) => {
                self.loop_edge(label, true)?;
                return Ok(false);
            }
            Stmt::ReturnPlace(..) | Stmt::Abort | Stmt::EliminateFalse => return Ok(false),
            Stmt::TokenStep(step)
                if matches!(
                    step.as_ref(),
                    TokenStep::Return(..) | TokenStep::RuntimeReturn(..)
                ) =>
            {
                return Ok(false);
            }
            Stmt::Ret(operand, names) => {
                if let [marker] = names.as_slice()
                    && let Some(site) = self.sites.remove(marker.as_str())
                {
                    let (Some(RuntimeTokenSite::Return), Some(entry)) = (&site.runtime, self.entry)
                    else {
                        return Err(self.lost_position());
                    };
                    self.lexical_at(&site.scopes);
                    let value = self.tree.node(site.source);
                    let (logical, mut tokens) = returned_values(
                        self.cx,
                        entry,
                        &self.tokens,
                        value,
                        entry.parameters.len(),
                    )?;
                    if let Some(record) = &entry.record_result {
                        let value =
                            returned_parts(self.cx, value, entry.outputs.len())?[record.position];
                        let binding = if matches!(value.kind(), K::CallExpr | K::WithPerms) {
                            value.index()
                        } else {
                            record::local_binding(self.cx, value)?
                        };
                        let local = self.records.owned(binding, value)?;
                        let mut transfer = record::Transfer {
                            logical,
                            tokens,
                            ..record::Transfer::default()
                        };
                        local.extract(binding, value, self.cx.parameters.len(), &mut transfer);
                        record::append_return_indices(
                            self.cx,
                            entry,
                            value,
                            local,
                            &mut transfer.logical,
                        )?;
                        self.append_contract_outputs(
                            value,
                            &transfer.logical,
                            &mut transfer.tokens,
                        )?;
                        transfer
                            .steps
                            .push(Stmt::TokenStep(Box::new(TokenStep::RuntimeReturn(
                                operand.clone(),
                                transfer.logical,
                                transfer.tokens,
                            ))));
                        *stmt = Stmt::Block(transfer.steps);
                        return Ok(false);
                    }
                    self.append_contract_outputs(value, &logical, &mut tokens)?;
                    if logical.is_empty() {
                        *names = tokens;
                    } else {
                        *stmt = Stmt::TokenStep(Box::new(TokenStep::RuntimeReturn(
                            operand.clone(),
                            logical,
                            tokens,
                        )));
                    }
                } else if self.entry.is_some_and(|entry| entry.contract_gives != 0) {
                    let signature = &self.cx.checked.sigs.fns[self.cx.function_id().0 as usize];
                    self.append_contract_outputs(self.tree.node(signature.node), &[], names)?;
                }
                return Ok(false);
            }
            Stmt::Var(name, Ty::Unit) => {
                if let Some(site) = self.sites.remove(name.as_str()) {
                    self.lexical_at(&site.scopes);
                    match site.runtime {
                        Some(RuntimeTokenSite::RecordConstruct(binding)) => {
                            let (code, record) = record::construct(
                                self.cx,
                                self.calls.schemas,
                                &self.tokens,
                                self.tree.node(site.source),
                                binding,
                            )?;
                            self.records.insert(binding, Rc::new(record));
                            self.track_live_tokens(&code);
                            *stmt = code;
                            return Ok(true);
                        }
                        Some(RuntimeTokenSite::RecordDestruct(binding)) => {
                            let source = self.tree.node(site.source);
                            let record = self.records.owned(binding, source)?;
                            let code = record::destruct(
                                self.cx,
                                &mut self.tokens,
                                source,
                                binding,
                                record,
                            )?;
                            self.track_live_tokens(&code);
                            *stmt = code;
                            return Ok(true);
                        }
                        Some(RuntimeTokenSite::RecordMove {
                            source,
                            destination,
                        }) => {
                            let statement = self.tree.node(site.source);
                            let record = self.records.owned(source, statement)?.clone();
                            if let Some(annotation) = statement.child(K::PathType)
                                && annotation.child(K::ValueArgs).is_some()
                            {
                                let (code, ascribed) = record::ascribe(
                                    self.cx,
                                    self.calls.schemas,
                                    annotation,
                                    statement,
                                    &record,
                                    source,
                                    destination,
                                )?;
                                self.records.insert(destination, Rc::new(ascribed));
                                self.track_live_tokens(&code);
                                *stmt = code;
                                return Ok(true);
                            }
                            self.records.insert(destination, record);
                            *stmt = record::relocate(source, destination);
                            return Ok(true);
                        }
                        Some(RuntimeTokenSite::RecordAlias {
                            source,
                            destination,
                        }) => {
                            self.records
                                .alias(source, destination, self.tree.node(site.source))?;
                            *stmt = Stmt::Skip;
                            return Ok(true);
                        }
                        Some(RuntimeTokenSite::TokenFieldAlias(binding)) => {
                            let (token, start) = record::field_alias(
                                self.cx,
                                &self.records,
                                &self.tokens,
                                self.tree.node(site.source),
                                binding,
                            )?;
                            if start.is_some() {
                                self.field_loans.insert(binding, token.name.clone());
                            }
                            self.tokens.insert(binding, token);
                            *stmt = start.unwrap_or(Stmt::Skip);
                            self.track_live_tokens(stmt);
                            return Ok(true);
                        }
                        Some(RuntimeTokenSite::ReleaseTokenFieldAlias(binding)) => {
                            *stmt = self
                                .field_loans
                                .get(&binding)
                                .cloned()
                                .map_or(Stmt::Skip, record::release_field_alias);
                            self.track_live_tokens(stmt);
                            return Ok(true);
                        }
                        _ => {}
                    }
                    if let Some(binding) = site.snapshot_binding {
                        let [snapshot] = site.snapshots.as_slice() else {
                            return Err(self.lost_position());
                        };
                        *stmt = self.snapshot(snapshot, binding)?;
                        return Ok(true);
                    }
                    let mut steps = Vec::new();
                    let mut places = BTreeMap::new();
                    for snapshot in &site.snapshots {
                        let position = match places.entry(snapshot.local.as_str()) {
                            std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
                            std::collections::btree_map::Entry::Vacant(entry) => {
                                let position = self.cx.parameters.len();
                                steps.push(self.snapshot(snapshot, u32::MAX)?);
                                *entry.insert(position)
                            }
                        };
                        self.cx.resource_snapshots.push((snapshot.source, position));
                    }
                    let mut loans = record::Loans::default();
                    let result_start = self.cx.parameters.len();
                    let source = self.tree.node(site.source);
                    let action = statement(
                        self.cx,
                        self.calls,
                        &mut self.tokens,
                        source,
                        Some(&ProofInputs {
                            requested: &self.bridges.inputs,
                            captures: &self.captures,
                        }),
                        Some(RuntimeStatement {
                            kind: site.runtime.as_ref(),
                            records: &mut self.records,
                            loans: &mut loans,
                        }),
                    );
                    self.cx.resource_snapshots.clear();
                    let mut action = action?;
                    if !self.bridges.inputs.is_empty() {
                        record_required_captures(&action, &mut self.used_captures);
                    }
                    if !self.bridges.outputs.is_empty()
                        && let Stmt::TokenStep(step) = &mut action
                        && matches!(
                            step.as_ref(),
                            TokenStep::Validate(..) | TokenStep::ValidateTwo(..)
                        )
                        && let Some((binding, domain)) = self.cx.parameters.last()
                        && self.bridges.outputs.contains(binding)
                    {
                        let predicate = proof_predicate(
                            &self.cx.parameters[..self.cx.parameters.len() - 1],
                            self.calls.witness_depth,
                            &self.captures,
                            domain,
                            self.tree.node(site.source),
                        )?;
                        if let TokenProof::Captured { captures, .. } = &predicate {
                            self.used_captures.extend(captures.iter().cloned());
                        }
                        let (name, operation) = match step.as_ref() {
                            TokenStep::Validate(token, name) => (
                                name.clone(),
                                TokenStep::ValidateProof(token.clone(), name.clone(), predicate),
                            ),
                            TokenStep::ValidateTwo(first, second, distinct, name) => (
                                name.clone(),
                                TokenStep::ValidateTwoProof(
                                    first.clone(),
                                    second.clone(),
                                    distinct.clone(),
                                    name.clone(),
                                    predicate,
                                ),
                            ),
                            _ => unreachable!("a validation action"),
                        };
                        self.cx.resource_proof_sources.insert(name, *binding);
                        **step = operation;
                    } else if !self.bridges.outputs.is_empty() {
                        let mut exports = self.export_call_results(result_start, source)?;
                        if !exports.is_empty() {
                            loans.append(&mut steps, action);
                            steps.append(&mut exports);
                            *stmt = Stmt::Block(steps);
                            self.track_live_tokens(stmt);
                            return Ok(true);
                        }
                    }
                    *stmt = if steps.is_empty() && loans.is_empty() {
                        action
                    } else {
                        loans.append(&mut steps, action);
                        Stmt::Block(steps)
                    };
                    self.track_live_tokens(stmt);
                }
            }
            _ => {}
        }
        Ok(true)
    }

    fn visit_case<'a>(&mut self, branches: impl IntoIterator<Item = &'a mut Stmt>) -> Result<bool> {
        let mut joined = None;
        for branch in branches {
            if let Some(after) = self.branch(branch)? {
                if let Some(expected) = &joined
                    && expected != &after
                {
                    return Err(Box::new(Diagnostic::new(
                        proverb_types::codes::MISMATCH,
                        "paths that merge must agree on which resource tokens are still held",
                        self.function().span(),
                        "the returned permission needs the same ownership on each path",
                    )));
                }
                joined = Some(after);
            }
        }
        if let Some(joined) = joined {
            self.tokens.live = Some(joined);
            Ok(true)
        } else {
            Ok(self.tokens.live.is_none())
        }
    }

    fn visit_loop(&mut self, label: &str, body: &mut Stmt) -> Result<bool> {
        let Some(entry) = &self.tokens.live else {
            self.branch(body)?;
            return Ok(true);
        };
        self.loops.push(OwnedLoop {
            label: label.to_owned(),
            entry: entry.clone(),
            exits: None,
        });
        let backedge = self.branch(body)?;
        let frame = self.loops.pop().expect("just visited this loop");
        if backedge.is_some_and(|backedge| backedge != frame.entry) {
            return Err(self.loop_ownership_error(true));
        }
        if let Some(exits) = frame.exits {
            self.tokens.live = Some(exits);
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn loop_edge(&mut self, label: &str, backedge: bool) -> Result<()> {
        let Some(live) = &self.tokens.live else {
            return Ok(());
        };
        let frame = self
            .loops
            .iter_mut()
            .rfind(|frame| frame.label == label)
            .expect("lowered loop transfer has an enclosing loop");
        // Names introduced during an iteration do not cross its edges.
        if backedge {
            if frame.entry.keys().any(|token| !live.contains_key(token)) {
                return Err(self.loop_ownership_error(true));
            }
        } else {
            let surviving = frame
                .entry
                .iter()
                .filter(|(token, _)| live.contains_key(*token));
            if let Some(exits) = &frame.exits {
                if !exits.iter().eq(surviving) {
                    return Err(self.loop_ownership_error(false));
                }
            } else {
                frame.exits = Some(
                    surviving
                        .map(|(name, scope)| (name.clone(), *scope))
                        .collect(),
                );
            }
        }
        Ok(())
    }

    fn loop_ownership_error(&self, backedge: bool) -> Box<Diagnostic> {
        let message = if backedge {
            "a loop iteration must preserve the resource tokens held at its start"
        } else {
            "exits from a loop must agree on which resource tokens are still held"
        };
        Box::new(Diagnostic::new(
            proverb_types::codes::MISMATCH,
            message,
            self.function().span(),
            "the token must be available on every path that reaches the same point",
        ))
    }

    fn branch(&mut self, body: &mut Stmt) -> Result<Option<LiveTokens>> {
        let depth = self.cx.parameters.len();
        let values = self.cx.local_values.len();
        let lexical = self.lexical.clone();
        let facts = self.cx.visible_facts.clone();
        let live = self.tokens.live.clone();
        let nested = self.tokens.branch.is_some();
        let unnamed = self.tokens.unnamed.len();
        let changes = self.tokens.branch.get_or_insert_with(Vec::new).len();
        let reaches_join = self.visit(body)?;
        self.lexical = lexical;
        self.cx.parameters.truncate(depth);
        self.cx.local_values.truncate(values);
        self.captures.split_off(&depth);
        self.cx.visible_facts = facts;
        self.tokens.unnamed.truncate(unnamed);
        for (binding, previous) in self.tokens.branch.as_mut().unwrap().drain(changes..).rev() {
            if let Some(token) = previous {
                self.tokens.tokens.insert(binding, token);
            } else {
                self.tokens.tokens.remove(&binding);
            }
        }
        if !nested {
            self.tokens.branch = None;
        }
        let after = std::mem::replace(&mut self.tokens.live, live);
        match (after, &self.tokens.live) {
            (Some(mut after), Some(before)) if reaches_join => {
                after.retain(|token, _| before.contains_key(token));
                Ok(Some(after))
            }
            _ => Ok(None),
        }
    }

    fn lexical_at(&mut self, scopes: &[u32]) {
        let shared = self
            .lexical
            .iter()
            .zip(scopes)
            .take_while(|((actual, _, _), expected)| actual == *expected)
            .count();
        if shared < self.lexical.len()
            && let Some(live) = &mut self.tokens.live
        {
            live.retain(|_, binding| binding.scope.is_none_or(|scope| scopes.contains(&scope)));
        }
        let depth = self.cx.parameters.len();
        if let Some(&(_, entry, values)) = self.lexical.get(shared) {
            self.cx.local_values.truncate(values);
            if entry < depth {
                // Keep the binder slots needed by token types. Only their
                // visibility in source proof search ends with the block.
                let hidden = (depth - entry) as u32;
                let mut facts = self.cx.visible_proof_parameters();
                facts.retain(|fact| matches!(fact, Term::Bound { index } if *index >= hidden));
                self.cx.visible_facts = Some((depth, facts));
            }
        }
        let values = self.cx.local_values.len();
        self.lexical.truncate(shared);
        self.lexical
            .extend(scopes[shared..].iter().map(|scope| (*scope, depth, values)));
    }
}
