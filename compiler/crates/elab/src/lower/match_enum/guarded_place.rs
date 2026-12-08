//! Test the payload by shared borrow. Only the selected binding arm may move its parent.
use super::*;

#[derive(Clone)]
struct GuardedVariant<'a> {
    fields: Vec<Node<'a>>,
    copies: Vec<GuardCopy>,
    guard: Node<'a>,
    body: Node<'a>,
}

#[derive(Clone)]
struct GuardCopy {
    index: usize,
    local: String,
    slot: Option<GuardSlot>,
}

#[derive(Clone)]
struct GuardSlot {
    place: Place,
    ty: CTy,
}

impl GuardSlot {
    fn ty(&self) -> CTy {
        CTy::Apply(crate::GUARD_COPY_ENUM.into(), vec![self.ty.clone()], vec![])
    }
}

pub(in crate::lower) struct GuardRestore {
    local: String,
    original: String,
    slot: GuardSlot,
}

impl<'a> Lw<'a> {
    pub(in crate::lower) fn guarded_place_match(
        &mut self,
        expr: Node<'a>,
        parent: Place,
        ty: Ty,
        (owner, arguments): (ItemId, proverb_types::List),
        dst: Option<Place>,
        returning: bool,
    ) -> R<()> {
        let unsupported = || ny(expr.span(), "here", "this guarded move from an enum place");
        let variants = &self.checked.sigs.adts[&owner].variants;
        let mut guarded = vec![vec![]; variants.len()];
        let arms = || expr.children().filter(|n| n.kind() == K::MatchArm);
        let mut suffix = Vec::new();
        let mut covered = vec![false; variants.len()];
        let mut guard_names = Vec::new();
        for arm in arms() {
            let pattern = arm_pattern(arm).ok_or_else(unsupported)?;
            if arm.child(K::If).is_none() {
                if names_fieldless_variant(arm) {
                    return Err(unsupported());
                }
                // Only commute a guard past an ordinary arm for a different
                // constructor. Keep ordinary arms in their original order.
                let named = arm.child(K::Ident).is_some();
                if pattern.kind() == K::WildPat {
                    if named {
                        return Err(unsupported());
                    }
                    covered.fill(true);
                } else {
                    let (variant_owner, tag) = self.payload_tag(pattern).ok_or_else(unsupported)?;
                    // A disjoint ordinary arm still appears in both
                    // dispatches. Proof replay needs one site per written
                    // proof and cannot replay those duplicated bodies yet.
                    if variant_owner != owner || (named && guarded[tag].is_empty()) {
                        return Err(unsupported());
                    }
                    covered[tag] = true;
                }
                suffix.push(arm);
                continue;
            }
            let (variant_owner, tag) = self.payload_tag(pattern).ok_or_else(unsupported)?;
            if variant_owner != owner {
                return Err(unsupported());
            }
            if covered[tag] {
                return Err(unsupported());
            }
            let [guard, body] = exprs(arm)[..] else {
                return Err(unsupported());
            };
            let fields: Vec<_> = pattern.children().filter(|n| !n.is_token()).collect();
            if fields.len() != variants[tag].payload.len() {
                return Err(unsupported());
            }
            let mut copies = Vec::new();
            for (index, &field) in fields.iter().enumerate() {
                if field.kind() == K::WildPat {
                    continue;
                }
                let binding = crate::pattern_binding(self.resolved, self.file, field)
                    .ok_or_else(unsupported)?;
                if field.child(K::Mut).is_some() && self.guard_uses_binding(guard, binding) {
                    let ty = self
                        .body
                        .locals
                        .get(&binding.index())
                        .ok_or_else(unsupported)?
                        .ty;
                    // A Copy binding used by the guard requires its own local.
                    // A non-Copy binding is inspected by shared hold regardless
                    // of whether the selected arm will have a mutable local.
                    if self.tys.copy(ty) {
                        let core = self.core_ty(ty, field.span())?;
                        let local = self.declare(binding.index(), binding.text(self.text));
                        let slot = if let Some(init) = self.initial_guard_scalar(ty) {
                            self.emit(Stmt::Var(local.clone(), core));
                            self.scopes
                                .last_mut()
                                .expect("match scope")
                                .push(local.clone());
                            self.emit(Stmt::Assign(Place::Loc(local.clone()), init));
                            None
                        } else {
                            if !self.can_discard(ty, field)? {
                                return Err(unsupported());
                            }
                            self.uses_guard_storage = true;
                            let storage = CTy::Apply(
                                crate::GUARD_COPY_ENUM.into(),
                                vec![core.clone()],
                                vec![],
                            );
                            let place = Place::Loc(self.temp(storage.clone()));
                            self.emit(Stmt::Assign(
                                place.clone(),
                                RVal::Variant(storage, "Empty".into(), vec![]),
                            ));
                            Some(GuardSlot { place, ty: core })
                        };
                        copies.push(GuardCopy { index, local, slot });
                    }
                }
            }
            if fields.iter().all(|field| field.kind() == K::WildPat) {
                return Err(unsupported());
            }
            if let Some(name) = arm.child(K::Ident) {
                guard_names.push((variants[tag].name.clone(), name.index()));
            }
            guarded[tag].push(GuardedVariant {
                fields,
                copies,
                guard,
                body,
            });
        }
        let suffix_arms = || suffix.iter().copied();
        // One matching guard per tag needs just its Boolean result. When a
        // tag has alternatives, zero means fall through; a successful
        // guard records the unique syntax node of its selected body.
        let numbered = guarded.iter().any(|cases| cases.len() > 1);
        let selected = Place::Loc(self.temp(if numbered { CTy::Int(32) } else { CTy::Bool }));
        let miss = if numbered {
            Operand::Nat(0)
        } else {
            Operand::Bool(false)
        };
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let mut permissions = self.permission_arms();
        let mut states = vec![];
        let mut openings = vec![];
        let mut inspect = vec![];
        let mut payload_names = Vec::with_capacity(variants.len());
        for (variant, candidate) in variants.iter().zip(&guarded) {
            let (binds, body) = if !candidate.is_empty() {
                self.test_payload_guards(candidate, &parent, &selected, numbered)?
            } else {
                (
                    vec![],
                    Stmt::Assign(selected.clone(), RVal::Use(miss.clone())),
                )
            };
            states.push(std::mem::replace(&mut self.deferred, before.clone()));
            openings.push(std::mem::replace(&mut self.opened, opened.clone()));
            if let Some(permissions) = &mut permissions {
                permissions.record(self, false, expr.span())?;
            }
            payload_names.push(binds.clone());
            inspect.push(Arm {
                variant: variant.name.clone(),
                binds,
                body,
            });
        }
        self.deferred = meet(states).unwrap_or(before);
        self.opened = self.agree(last_token(expr), openings)?.unwrap_or(opened);
        if let Some(permissions) = permissions {
            permissions.finish(self);
        }
        let names = (!guard_names.is_empty()).then_some(PatternNames::Cases(guard_names));
        self.emit_enum_match(
            expr,
            |arms| Stmt::CasePlace(proverb_core::CaseAccess::ShareBound, parent.clone(), arms),
            inspect,
            names.clone(),
            true,
        )?;

        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let permissions = self.permission_context();
        let subject = || Subject::MoveBound(parent.clone(), Some((ty, expr.span())));
        let fallthrough = self.plan_enum_arms(expr, subject(), owner, arguments, suffix_arms())?;
        let mut paths = fallthrough.paths.clone();
        for ((path, guards), slots) in paths.iter_mut().zip(guarded).zip(payload_names) {
            if guards.is_empty() {
                continue;
            }
            *path = VariantPath {
                selected_arm: (guards.len() > 1).then(|| selected.clone()),
                binds: slots,
                candidates: guards
                    .into_iter()
                    .map(|candidate| Candidate {
                        guard: None,
                        body: candidate.body,
                    })
                    .collect(),
                ..Default::default()
            };
        }
        self.open();
        let continues = self.emit_dispatch(
            expr,
            EnumDispatch {
                subject: subject(),
                owner: Discriminant::Enum(owner),
                paths,
                names,
            },
            dst.clone(),
            returning,
        )?;
        let yes = self.end_branch(!continues);
        let yes_state = std::mem::replace(&mut self.deferred, before);
        let yes_open = std::mem::replace(&mut self.opened, opened);
        let yes_permissions = self.replace_permission_context(permissions);
        let (no, ended) = if let Some(last) = suffix_arms().next()
            && suffix_arms().nth(1).is_none()
            && arm_pattern(last).is_some_and(|p| p.kind() == K::WildPat)
        {
            let body = first_expr(last).ok_or_else(unsupported)?;
            self.guarded_candidates(
                &[Candidate { guard: None, body }],
                dst,
                returning,
                expr.span(),
            )?
        } else {
            self.open();
            let ended = !self.emit_dispatch(expr, fallthrough, dst, returning)?;
            (self.end_branch(ended), ended)
        };
        self.join_match_paths(
            yes_state,
            yes_open,
            yes_permissions,
            !continues,
            ended,
            expr.span(),
        )?;
        let matched = if numbered {
            self.selected_test(&selected, "ne", 0)
        } else {
            Operand::Move(selected)
        };
        self.emit_conditional(matched, yes, no, continues || !ended, expr.span())
    }

    // Every path through the inspection case must leave the same live
    // locals. Only a matching guard overwrites its copy and only the
    // corresponding successful body can read it.
    fn initial_guard_scalar(&self, ty: Ty) -> Option<RVal> {
        Some(RVal::Use(match self.tys.kind(ty) {
            Kind::Int(ty) => self.integer_operand(ty, "0".into()),
            Kind::Bool => Operand::Bool(false),
            Kind::Char => Operand::Char(0),
            Kind::Float(width @ (32 | 64)) => {
                let int = if width == 32 { IntTy::U32 } else { IntTy::U64 };
                return Some(RVal::Unary(
                    proverb_core::UnaryOp::FloatFromBits,
                    self.integer_operand(int, "0".into()),
                ));
            }
            Kind::Tuple(types) if self.tys.list_empty(types) => Operand::Unit,
            _ => return None,
        }))
    }

    fn run_payload_guard(
        &mut self,
        candidate: &GuardedVariant<'a>,
        views: &[String],
        result: Place,
    ) -> R<()> {
        let local_storage = candidate.copies.iter().any(|copy| copy.slot.is_some());
        if local_storage {
            self.open();
        }
        for copy in &candidate.copies {
            let local = Place::Loc(copy.local.clone());
            if let Some(slot) = &copy.slot {
                self.emit(Stmt::Var(copy.local.clone(), slot.ty.clone()));
                self.scopes
                    .last_mut()
                    .expect("guard locals")
                    .push(copy.local.clone());
                self.guard_restores
                    .entry(candidate.body.index())
                    .or_default()
                    .push(GuardRestore {
                        local: copy.local.clone(),
                        original: views[copy.index].clone(),
                        slot: slot.clone(),
                    });
            } else {
                self.emit(Stmt::Drop(local.clone()));
            }
            self.emit(Stmt::Assign(
                local,
                RVal::Use(Operand::Copy(Place::Loc(views[copy.index].clone()))),
            ));
        }

        self.compute_into(candidate.guard, result)?;
        if local_storage {
            for copy in &candidate.copies {
                if let Some(slot) = &copy.slot {
                    self.whole(&copy.local, candidate.guard.span())?;
                    self.emit(Stmt::Drop(slot.place.clone()));
                    self.emit(Stmt::Assign(
                        slot.place.clone(),
                        RVal::Variant(
                            slot.ty(),
                            "Full".into(),
                            vec![Operand::Copy(Place::Loc(copy.local.clone()))],
                        ),
                    ));
                }
            }
            let guard = self.end_branch(false);
            self.emit(guard);
        }
        Ok(())
    }

    pub(in crate::lower) fn restore_guard_copies(&mut self, body: Node<'a>) -> R<()> {
        let Some(restores) = self.guard_restores.remove(&body.index()) else {
            return Ok(());
        };
        for restore in restores {
            let local = Place::Loc(restore.local.clone());
            self.emit(Stmt::Var(restore.local.clone(), restore.slot.ty));
            self.scopes
                .last_mut()
                .expect("selected body")
                .push(restore.local);
            let payload = self.fresh_name();
            // This source arm was selected only after its guard saved Full.
            // Core requires both storage tags to leave the local initialized.
            self.emit_enum_match(
                body,
                |arms| Stmt::CaseE(Operand::Copy(restore.slot.place), arms),
                vec![
                    Arm {
                        variant: "Empty".into(),
                        binds: vec![],
                        body: Stmt::Assign(
                            local.clone(),
                            RVal::Use(Operand::Copy(Place::Loc(restore.original))),
                        ),
                    },
                    Arm {
                        variant: "Full".into(),
                        binds: vec![payload.clone()],
                        body: Stmt::Block(vec![
                            Stmt::Assign(
                                local,
                                RVal::Use(Operand::Move(Place::Loc(payload.clone()))),
                            ),
                            Stmt::End(payload),
                        ]),
                    },
                ],
                None,
                true,
            )?;
        }
        Ok(())
    }

    fn test_payload_guards(
        &mut self,
        cases: &[GuardedVariant<'a>],
        parent: &Place,
        selected: &Place,
        numbered: bool,
    ) -> R<(Vec<String>, Stmt)> {
        self.open();
        let first = &cases[0];
        let views = self.payload_slots(first.fields.len());
        for case in cases {
            for (index, (&field, slot)) in case.fields.iter().zip(&views).enumerate() {
                if field.kind() != K::WildPat && !case.copies.iter().any(|copy| copy.index == index)
                {
                    self.name_match_binding(field, slot, None)?;
                }
            }
        }
        for (field, name) in first.fields.iter().zip(&views) {
            self.aliases.push(Alias {
                core: name.clone(),
                place: parent.clone(),
                mode: Mode::Shr,
                depth: self.scopes.len(),
                name: self.source_name(name),
                shown: self.source_name(parent.root()),
                at: field.span(),
                lifetime: None,
                token_field: None,
                borrowed_permission: None,
                temporary: false,
                guard_binding: true,
            });
        }
        if numbered {
            self.guard_choice(cases, &views, selected)?;
        } else {
            self.run_payload_guard(first, &views, selected.clone())?;
        }
        self.release(self.scopes.len(), first.guard.span(), true)?;
        Ok((views, self.end_branch(false)))
    }

    fn guard_choice(
        &mut self,
        cases: &[GuardedVariant<'a>],
        views: &[String],
        selected: &Place,
    ) -> R<()> {
        let Some((first, rest)) = cases.split_first() else {
            self.emit(Stmt::Assign(selected.clone(), RVal::Use(Operand::Nat(0))));
            return Ok(());
        };
        let test = if first.copies.is_empty() {
            self.operand(first.guard)?
        } else {
            let result = Place::Loc(self.temp(CTy::Bool));
            self.run_payload_guard(first, views, result.clone())?;
            Operand::Move(result)
        };
        self.settle();
        let yes = Stmt::Assign(
            selected.clone(),
            RVal::Use(Operand::Nat(u64::from(first.body.index()))),
        );
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let permissions = self.permission_context();
        self.open();
        self.guard_choice(rest, views, selected)?;
        let no = self.end_branch(false);
        self.join_match_paths(
            before,
            opened,
            permissions,
            false,
            false,
            first.guard.span(),
        )?;
        self.emit_conditional(test, yes, no, true, first.guard.span())
    }

    fn selected_test(&mut self, selected: &Place, operator: &str, id: u32) -> Operand {
        let test = Place::Loc(self.temp(CTy::Bool));
        self.emit(Stmt::Assign(
            test.clone(),
            RVal::Prim(
                operator.into(),
                Operand::Copy(selected.clone()),
                Operand::Nat(u64::from(id)),
            ),
        ));
        Operand::Move(test)
    }

    /// Guards have already executed while the fields were borrowed. Dispatch
    /// only on the recorded choice after the selected variant has been moved.
    pub(super) fn selected_guard_body(
        &mut self,
        selected: &Place,
        cases: &[Candidate<'a>],
        dst: Option<Place>,
        returning: bool,
        at: Span,
    ) -> R<(Stmt, bool)> {
        let (first, rest) = cases
            .split_first()
            .expect("selected variant has a binding arm");
        if rest.is_empty() {
            return self.guarded_candidates(cases, dst, returning, at);
        }
        self.open();
        let test = self.selected_test(selected, "eq", first.body.index());
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let permissions = self.permission_context();
        let (yes, yes_ended) =
            self.guarded_candidates(std::slice::from_ref(first), dst.clone(), returning, at)?;
        let yes_state = std::mem::replace(&mut self.deferred, before);
        let yes_open = std::mem::replace(&mut self.opened, opened);
        let yes_permissions = self.replace_permission_context(permissions);
        let (no, no_ended) = self.selected_guard_body(selected, rest, dst, returning, at)?;
        self.join_match_paths(
            yes_state,
            yes_open,
            yes_permissions,
            yes_ended,
            no_ended,
            at,
        )?;
        let ended = yes_ended && no_ended;
        self.emit_conditional(test, yes, no, !ended, at)?;
        Ok((self.end_branch(ended), ended))
    }
}
