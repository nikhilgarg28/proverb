//! Lower the ownership context of source resource steps to Core's `L`.
use super::{Generic, K, Lw, Names, Node, Place, R, RVal, exprs, first_expr, ny};
use proverb_core::{LArg, Mode, Operand, Param, Stmt, Ty};
use proverb_syntax::{Diagnostic, Span};
use proverb_types::FnId;

pub(super) fn transfers(names: &Names, id: FnId) -> bool {
    names.lifetime_gives.contains_key(&id)
        || names
            .lifetime_needs
            .get(&id)
            .is_some_and(|needs| needs.iter().any(|param| param.mode != Mode::Shr))
}

pub(super) fn keys_from_needs(names: &Names, id: FnId, generics: &[Generic]) -> bool {
    names.lifetime_needs.get(&id).is_some_and(|needs| {
        generics
            .iter()
            .filter(|g| g.opaque_index.is_some())
            .all(|key| {
                needs.iter().any(|need| {
                    crate::permissions::lifetime_key(&need.ty) == Some(key.name.as_str())
                })
            })
    })
}

pub(super) fn check_control_flow(block: Node<'_>, runtime: bool) -> R<()> {
    fn unsupported(node: Node<'_>, runtime: bool) -> Option<Span> {
        match node.kind() {
            K::IfExpr | K::MatchExpr | K::Block | K::LoopExpr | K::WhileExpr if !runtime => {
                Some(node.span())
            }
            K::ForExpr | K::UsingExpr | K::UsingStmt => Some(node.span()),
            K::FnItem => None,
            _ => node
                .children()
                .filter(|n| !n.is_token())
                .find_map(|child| unsupported(child, runtime)),
        }
    }
    if let Some(span) = block
        .children()
        .filter(|n| !n.is_token())
        .find_map(|node| unsupported(node, runtime))
    {
        return Err(ny(
            span,
            "this control flow",
            "nested control flow in a function that transfers permissions",
        ));
    }
    Ok(())
}

fn compatible(actual: Mode, expected: Mode) -> bool {
    match expected {
        Mode::Val => actual == Mode::Val,
        Mode::Mut => actual != Mode::Shr,
        Mode::Shr => true,
    }
}

fn newest(context: &[Param], accepts: impl Fn(&Param) -> bool) -> Option<&Param> {
    let eligible = context
        .iter()
        .rev()
        .filter(|permission| accepts(permission));
    eligible
        .clone()
        .find(|param| param.name.starts_with("$alive "))
        .or_else(|| eligible.clone().next())
}

pub(super) fn argument(mode: Mode, name: String) -> LArg {
    match mode {
        Mode::Val => LArg::Own(name),
        Mode::Shr => LArg::Shr(name),
        Mode::Mut => LArg::Mut(name),
    }
}

impl<'a> Lw<'a> {
    pub(super) fn permission_context(&self) -> Option<Vec<Param>> {
        self.tracks_permissions
            .then(|| self.resource_permissions.clone())
    }

    pub(super) fn permission_arms(&self) -> Option<PermissionArms> {
        self.permission_context().map(|entry| PermissionArms {
            entry,
            reaching: None,
        })
    }

    pub(super) fn replace_permission_context(
        &mut self,
        incoming: Option<Vec<Param>>,
    ) -> Option<Vec<Param>> {
        incoming.map(|entry| std::mem::replace(&mut self.resource_permissions, entry))
    }

    pub(super) fn check_scope_permissions(&self, entry: &[Param], at: Span) -> R<()> {
        if let Some(permission) = self
            .resource_permissions
            .iter()
            .find(|permission| permission.mode == Mode::Val && !entry.contains(permission))
        {
            return Err(Box::new(
                Diagnostic::new(
                    crate::codes::DISCARD_REQUIRED,
                    format!(
                        "{} is still owned at the end of this block",
                        self.permission_name(permission)
                    ),
                    at,
                    "leaving this block would discard an owned permission",
                )
                .help("consume the permission here or return it from the function"),
            ));
        }
        Ok(())
    }

    fn permission_name(&self, permission: &Param) -> String {
        if permission.name.starts_with("$alive ") {
            "an unnamed Alive permission".into()
        } else {
            format!("`{}`", self.source_name(&permission.name))
        }
    }

    /// The active context is the second arm. Only paths reaching the join
    /// participate, and their live permissions must agree by binding and type.
    pub(super) fn join_permissions(
        &mut self,
        first: Vec<Param>,
        first_ended: bool,
        second_ended: bool,
        at: Span,
    ) -> R<()> {
        if first_ended {
            return Ok(());
        }
        if second_ended {
            self.resource_permissions = first;
            return Ok(());
        }
        self.check_permissions_agree(
            &first,
            at,
            "the two paths that continue must agree on which permissions they own",
        )
    }

    pub(super) fn check_permissions_agree(
        &self,
        expected: &[Param],
        at: Span,
        label: &str,
    ) -> R<()> {
        if let Some(permission) = expected
            .iter()
            .find(|p| !self.resource_permissions.contains(p))
            .or_else(|| {
                self.resource_permissions
                    .iter()
                    .find(|p| !expected.contains(p))
            })
        {
            return Err(Box::new(
                Diagnostic::new(
                    crate::codes::PERMISSION_ON_ONE_PATH,
                    format!(
                        "{} is available on only one path",
                        self.permission_name(permission)
                    ),
                    at,
                    label,
                )
                .help("keep the same permissions on each path that reaches here"),
            ));
        }
        Ok(())
    }

    pub(super) fn bind_resource_inputs(&mut self, declaration: Node<'a>) {
        for permission in &self.resource_permissions {
            self.taken.insert(permission.name.clone());
        }
        for entry in declaration
            .child(K::Needs)
            .into_iter()
            .flat_map(|n| n.children())
        {
            let Some(name) = entry.child(K::Ident) else {
                continue;
            };
            let text = name.text(self.text);
            if self.resource_permissions.iter().any(|p| p.name == text) {
                self.names.insert(name.index(), text.to_owned());
            }
        }
    }

    pub(super) fn emit_return(&mut self, value: Operand, at: Span) -> R<()> {
        self.emit_return_with(value, at, Vec::new())
    }

    pub(super) fn return_permission(&mut self, value: Node<'a>) -> R<()> {
        let expected = self.tys.names.lifetime_gives[&self.current][0].ty.clone();
        let name = self.owned_permission(value, &expected)?;
        self.release(0, value.span(), false)?;
        self.returning(value.span())?;
        self.emit_return_with(Operand::Unit, value.span(), vec![name])
    }

    fn emit_return_with(&mut self, value: Operand, at: Span, mut returned: Vec<String>) -> R<()> {
        if self.tracks_permissions {
            if let Some(gives) = self.tys.names.lifetime_gives.get(&self.current) {
                for param in gives.iter().skip(returned.len()) {
                    let Some(permission) = newest(&self.resource_permissions, |held| {
                        held.ty == param.ty && held.mode == Mode::Val
                    }) else {
                        return Err(Box::new(Diagnostic::new(
                            crate::codes::PERMISSION_NOT_IN_SCOPE,
                            "cannot return the Alive permission this function promises",
                            at,
                            "no owned permission in scope for the promised lifetime",
                        )));
                    };
                    let name = permission.name.clone();
                    self.remove_resource_permission(&name);
                    returned.push(name);
                }
            }
            if let Some(held) = self
                .resource_permissions
                .iter()
                .rev()
                .find(|p| p.mode == Mode::Val)
            {
                let message = if held.name.starts_with("$alive ") {
                    "an owned Alive permission is still held".to_owned()
                } else {
                    format!(
                        "`{}` still holds an owned Alive permission",
                        self.source_name(&held.name)
                    )
                };
                return Err(Box::new(Diagnostic::new(
                    crate::codes::DISCARD_REQUIRED,
                    message,
                    at,
                    "returning here would discard a linear permission",
                ).help("return the permission in `gives` or pass it to an operation that consumes it")));
            }
        }
        self.emit(Stmt::Ret(value, returned));
        Ok(())
    }

    pub(super) fn remove_resource_permission(&mut self, name: &str) {
        self.resource_permissions.retain(|param| param.name != name);
    }

    pub(super) fn record_permission(&mut self, name: String, ty: Ty) {
        self.resource_permissions.push(Param {
            name,
            ty,
            mode: Mode::Val,
        });
    }

    pub(super) fn contract_call(
        &mut self,
        expression: Node<'a>,
        binds: Option<Node<'a>>,
        ordinary_result: Option<String>,
    ) -> R<RVal> {
        let (call, arguments) = if expression.kind() == K::WithPerms {
            (
                first_expr(expression).ok_or_else(|| {
                    ny(
                        expression.span(),
                        "here",
                        "permission arguments without a call",
                    )
                })?,
                expression
                    .child(K::Args)
                    .or_else(|| expression.child(K::NamedPerms)),
            )
        } else {
            (expression, None)
        };
        let Some((_, callee)) = self.fn_called(call).filter(|_| call.kind() == K::CallExpr) else {
            return Err(ny(
                expression.span(),
                "here",
                "permission arguments or bindings without a directly named call",
            ));
        };
        if let Some(named) = arguments.filter(|list| list.kind() == K::NamedPerms) {
            let declaration = self
                .resolved
                .world
                .file(callee.file)
                .parsed
                .tree
                .node(callee.node);
            if callee.unit_needs.is_empty()
                || proverb_types::items::contract_entries(declaration, K::Needs).count()
                    != callee.unit_needs.len()
            {
                return Err(ny(
                    named.span(),
                    "named arguments here",
                    "named entries on this kind of contract",
                ));
            }
        }
        self.call_with_permissions(call, arguments, binds, ordinary_result)
    }

    pub(super) fn bind_permission_call(
        &mut self,
        value: Node<'a>,
        binds: Option<Node<'a>>,
        name: String,
    ) -> R<()> {
        let result = self.contract_call(value, binds, Some(name))?;
        if result != RVal::Use(Operand::Unit) {
            let unit = self.temp(Ty::Unit);
            self.emit(Stmt::Assign(Place::Loc(unit), result));
        }
        Ok(())
    }

    pub(super) fn resource_call(
        &mut self,
        id: FnId,
        call: Node<'a>,
        arguments: Option<Node<'a>>,
        binds: Option<Node<'a>>,
        ordinary_result: Option<String>,
    ) -> R<()> {
        let signature = &self.checked.sigs.fns[id.0 as usize];
        let selected = if signature
            .generics
            .iter()
            .any(|g| g.kind == super::GenericKind::Type)
        {
            let target = self.body.calls.get(&call.index()).ok_or_else(|| {
                ny(
                    call.span(),
                    "called here",
                    "a generic resource step without retained type arguments",
                )
            })?;
            Some(self.call_target(target, call.span())?)
        } else {
            None
        };
        let (passed, outputs) =
            self.call_permissions(id, call, arguments, binds, ordinary_result, None)?;
        self.emit(if let Some(selected) = selected {
            Stmt::StepInstance(selected, passed, outputs)
        } else {
            Stmt::Step(self.tys.names.fns[&id].clone(), passed, outputs)
        });
        Ok(())
    }

    pub(super) fn call_permissions(
        &mut self,
        id: FnId,
        call: Node<'a>,
        arguments: Option<Node<'a>>,
        binds: Option<Node<'a>>,
        ordinary_result: Option<String>,
        evaluated: Option<Vec<LArg>>,
    ) -> R<(Vec<LArg>, Vec<String>)> {
        if let Some(named) = binds.and_then(|binds| binds.child(K::NamedPerms)) {
            return Err(ny(
                named.span(),
                "named bindings here",
                "named results on this kind of contract",
            ));
        }
        let names = self.tys.names;
        if names.lifetime_needs.is_empty()
            && names.lifetime_gives.is_empty()
            && arguments.is_none()
            && binds.is_none()
            && ordinary_result.is_none()
        {
            return Ok((Vec::new(), Vec::new()));
        }
        let ordinary = names
            .ordinary_permissions
            .get(&id)
            .copied()
            .unwrap_or_default();
        if ordinary.output != ordinary_result.is_some() {
            return Err(ny(
                call.span(),
                "this result",
                "a permission result without a consuming binding",
            ));
        }
        if !self.tracks_permissions {
            if transfers(names, id)
                || ordinary.inputs != 0
                || arguments.is_some()
                || binds.is_some()
            {
                return Err(ny(
                    call.span(),
                    "this call",
                    "permission transfer in a function without a permission transfer contract",
                ));
            }
            return Ok((self.lifetime_arguments(id, call)?, Vec::new()));
        }
        let needs = names
            .lifetime_needs
            .get(&id)
            .map(Vec::as_slice)
            .unwrap_or_default();
        let gives = names
            .lifetime_gives
            .get(&id)
            .map(Vec::as_slice)
            .unwrap_or_default();
        if needs.is_empty() && gives.is_empty() && arguments.is_none() && binds.is_none() {
            return Ok((Vec::new(), Vec::new()));
        }
        if arguments.is_some() || binds.is_some() {
            let target = &self.checked.sigs.fns[id.0 as usize];
            let source = self
                .resolved
                .world
                .file(target.file)
                .parsed
                .tree
                .node(target.node);
            for (written, clause, covered) in [
                (arguments, K::Needs, needs.len() - ordinary.inputs),
                (binds, K::Gives, gives.len() - usize::from(ordinary.output)),
            ] {
                let total = source
                    .child(clause)
                    .into_iter()
                    .flat_map(|n| n.children())
                    .filter(|n| {
                        n.kind() == K::ContractItem
                            && (clause != K::Needs || proverb_types::items::unit_need(*n).is_none())
                    })
                    .count();
                if let Some(written) = written
                    && total != covered
                {
                    return Err(ny(
                        written.span(),
                        "this contract list",
                        "explicit bindings or arguments mixing proofs and permissions",
                    ));
                }
            }
        }
        let substitution = self.lifetime_substitution(id, call, needs)?;
        let ordinary_arguments = if ordinary.inputs == 0 || evaluated.is_some() {
            Vec::new()
        } else {
            call.child(K::Args).map(exprs).unwrap_or_default()
        };
        let evaluated_count = evaluated
            .as_ref()
            .map_or(ordinary_arguments.len(), Vec::len);
        if evaluated_count != ordinary.inputs {
            return Err(ny(
                call.span(),
                "these arguments",
                "a mixed data and permission argument list",
            ));
        }
        let explicit = arguments.map(|list| {
            let mut unit = self.checked.sigs.fns[id.0 as usize]
                .unit_needs
                .iter()
                .peekable();
            exprs(list)
                .into_iter()
                .enumerate()
                .filter_map(|(position, value)| {
                    if unit.peek().is_some_and(|slot| slot.position == position) {
                        unit.next();
                        None
                    } else {
                        Some(value)
                    }
                })
                .collect::<Vec<_>>()
        });
        if explicit
            .as_ref()
            .is_some_and(|args| args.len() != needs.len() - ordinary.inputs)
        {
            return Err(ny(
                call.span(),
                "these arguments",
                "a call with a different number of explicit permission arguments from its needs",
            ));
        }
        let mut passed = evaluated.unwrap_or_default();
        passed.reserve(needs.len() - passed.len());
        for (index, need) in needs.iter().enumerate().skip(passed.len()) {
            let expected = substitution.ty(&need.ty);
            let supplied = ordinary_arguments.get(index).copied().or_else(|| {
                explicit
                    .as_ref()?
                    .get(index.checked_sub(ordinary.inputs)?)
                    .copied()
            });
            let selected =
                self.resource_argument(need.mode, &expected, supplied, &passed, call.span())?;
            passed.push(argument(need.mode, selected));
        }
        let named: Vec<_> = binds
            .into_iter()
            .flat_map(|n| n.children())
            .filter(|n| matches!(n.kind(), K::Ident | K::Underscore))
            .collect();
        if binds.is_some() && named.len() != gives.len() - usize::from(ordinary.output) {
            return Err(ny(
                call.span(),
                "these results",
                "a call with a different number of permission bindings from its gives",
            ));
        }
        let mut outputs = Vec::with_capacity(gives.len());
        for (index, result) in gives.iter().enumerate() {
            let name = if index == 0
                && let Some(name) = &ordinary_result
            {
                name.clone()
            } else if let Some(bind) = index
                .checked_sub(usize::from(ordinary.output))
                .and_then(|at| named.get(at))
                .filter(|b| b.kind() == K::Ident)
            {
                self.declare(bind.index(), bind.text(self.text))
            } else {
                format!("$alive {}", self.fresh_name())
            };
            self.resource_permissions.push(Param {
                name: name.clone(),
                mode: Mode::Val,
                ty: substitution.ty(&result.ty),
            });
            outputs.push(name);
        }
        Ok((passed, outputs))
    }

    pub(super) fn ordinary_needs_at_call(&self, id: FnId, call: Node<'a>) -> R<Vec<Param>> {
        let Some(ordinary) = self.tys.names.ordinary_permissions.get(&id) else {
            return Ok(Vec::new());
        };
        if ordinary.inputs == 0 {
            return Ok(Vec::new());
        }
        let needs = &self.tys.names.lifetime_needs[&id];
        let substitution = self.lifetime_substitution(id, call, needs)?;
        Ok(needs
            .iter()
            .take(ordinary.inputs)
            .map(|param| Param {
                name: param.name.clone(),
                ty: substitution.ty(&param.ty),
                mode: param.mode,
            })
            .collect())
    }

    pub(super) fn resource_argument(
        &mut self,
        mode: Mode,
        expected: &Ty,
        explicit: Option<Node<'a>>,
        passed: &[LArg],
        at: Span,
    ) -> R<String> {
        if mode == Mode::Val
            && let Some(field) = explicit.filter(|n| n.kind() == K::FieldExpr)
        {
            return self.owned_permission(field, expected);
        }
        let explicit_name = explicit
            .map(|node| {
                let (place, written) = if node.kind() == K::RefExpr {
                    (
                        first_expr(node),
                        if node.child(K::Mut).is_some() {
                            Mode::Mut
                        } else {
                            Mode::Shr
                        },
                    )
                } else {
                    (Some(node), Mode::Val)
                };
                place
                    .filter(|p| p.kind() == K::PathExpr && written == mode)
                    .and_then(|p| self.local_of(p))
                    .and_then(|decl| self.names.get(&decl))
                    .ok_or_else(|| {
                        ny(
                            node.span(),
                            "this argument",
                            "a permission argument other than a local name in the required mode",
                        )
                    })
            })
            .transpose()?;
        let Some(selected) = newest(&self.resource_permissions, |held| {
            held.ty == *expected
                && compatible(held.mode, mode)
                && explicit_name.is_none_or(|named| *named == held.name)
                && (mode == Mode::Shr
                    || !self.aliases.iter().any(|alias| {
                        alias.borrowed_permission.as_deref() == Some(held.name.as_str())
                    }))
                && passed
                    .iter()
                    .chain(&self.argument_permissions)
                    .all(|arg| match arg {
                        LArg::Shr(name) => name != &held.name || mode == Mode::Shr,
                        LArg::Own(name) | LArg::Mut(name) => name != &held.name,
                    })
        }) else {
            return Err(Box::new(Diagnostic::new(
                crate::codes::PERMISSION_NOT_IN_SCOPE,
                "this call needs an available Alive permission for its lifetime",
                explicit.map_or(at, Node::span),
                "no permission in scope matches the lifetime and passing mode",
            )));
        };
        let name = selected.name.clone();
        if mode == Mode::Val {
            self.remove_resource_permission(&name);
        }
        Ok(name)
    }
}

/// Ownership for a dispatch whose arms all start from the same context.
/// Keep a single representative of the arms that reach the join.
pub(super) struct PermissionArms {
    entry: Vec<Param>,
    reaching: Option<Vec<Param>>,
}

impl PermissionArms {
    pub(super) fn record(&mut self, lower: &mut Lw<'_>, ended: bool, at: Span) -> R<()> {
        if !ended {
            lower.check_scope_permissions(&self.entry, at)?;
            if let Some(reaching) = &self.reaching {
                lower.check_permissions_agree(
                    reaching,
                    at,
                    "the arms that continue must agree on which permissions they own",
                )?;
            } else {
                self.reaching = Some(std::mem::take(&mut lower.resource_permissions));
            }
        }
        lower.resource_permissions.clone_from(&self.entry);
        Ok(())
    }

    pub(super) fn finish(self, lower: &mut Lw<'_>) {
        lower.resource_permissions = self.reaching.unwrap_or(self.entry);
    }
}
