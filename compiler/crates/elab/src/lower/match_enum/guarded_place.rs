//! Test the payload by shared borrow. Only the selected binding arm may move its parent.
use super::*;

#[derive(Clone)]
struct GuardedVariant<'a> {
    fields: Vec<Node<'a>>,
    guard: Node<'a>,
    body: Node<'a>,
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
        let mut guarded = vec![None; variants.len()];
        let arms = || expr.children().filter(|n| n.kind() == K::MatchArm);
        let mut prefix = 0;
        for arm in arms().take_while(|arm| arm.child(K::If).is_some()) {
            let pattern = arm_pattern(arm).ok_or_else(unsupported)?;
            let (_, tag) = self.payload_tag(pattern).ok_or_else(unsupported)?;
            let [guard, body] = exprs(arm)[..] else {
                return Err(unsupported());
            };
            let fields: Vec<_> = pattern.children().filter(|n| !n.is_token()).collect();
            if arm.child(K::Ident).is_some()
                || guarded[tag].is_some()
                || !fields.iter().any(|p| p.kind() == K::IdentPat)
                || fields.iter().any(|p| {
                    p.kind() != K::WildPat
                        && (crate::pattern_binding(self.resolved, self.file, *p).is_none()
                            || p.child(K::Mut).is_some())
                })
            {
                return Err(unsupported());
            }
            guarded[tag] = Some(GuardedVariant {
                fields,
                guard,
                body,
            });
            prefix += 1;
        }
        let suffix_arms = || arms().skip(prefix);
        if prefix == 0
            || suffix_arms().any(|arm| {
                arm.child(K::If).is_some()
                    || names_fieldless_variant(arm)
                    || arm.child(K::Ident).is_some()
            })
        {
            return Err(unsupported());
        }
        let selected = Place::Loc(self.temp(CTy::Bool));
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let mut states = vec![];
        let mut openings = vec![];
        let mut inspect = vec![];
        for (variant, candidate) in variants.iter().zip(&guarded) {
            let (binds, body) = if let Some(candidate) = candidate {
                self.test_payload_guard(candidate, &parent, &selected)?
            } else {
                (
                    vec![],
                    Stmt::Assign(selected.clone(), RVal::Use(Operand::Bool(false))),
                )
            };
            states.push(std::mem::replace(&mut self.deferred, before.clone()));
            openings.push(std::mem::replace(&mut self.opened, opened.clone()));
            inspect.push(Arm {
                variant: variant.name.clone(),
                binds,
                body,
            });
        }
        self.deferred = meet(states).unwrap_or(before);
        self.opened = self.agree(last_token(expr), openings)?.unwrap_or(opened);
        self.emit_enum_match(
            expr,
            |arms| Stmt::CasePlace(proverb_core::CaseAccess::ShareBound, parent.clone(), arms),
            inspect,
            None,
            true,
        )?;

        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let subject = || Subject::MoveBound(parent.clone(), Some((ty, expr.span())));
        let suffix = self.plan_enum_arms(expr, subject(), owner, arguments, suffix_arms())?;
        let mut paths = suffix.paths.clone();
        for (path, candidate) in paths.iter_mut().zip(guarded) {
            let Some(candidate) = candidate else { continue };
            let slots = self.payload_slots(candidate.fields.len());
            for (field, slot) in candidate.fields.iter().zip(&slots) {
                if field.kind() != K::WildPat {
                    self.name_match_binding(*field, slot, None)?;
                }
            }
            *path = VariantPath {
                binds: slots,
                candidates: vec![Candidate {
                    guard: None,
                    body: candidate.body,
                }],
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
                names: None,
            },
            dst.clone(),
            returning,
        )?;
        let yes = self.end_branch(!continues);
        let yes_state = std::mem::replace(&mut self.deferred, before);
        let yes_open = std::mem::replace(&mut self.opened, opened);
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
            let ended = !self.emit_dispatch(expr, suffix, dst, returning)?;
            (self.end_branch(ended), ended)
        };
        self.join_match_paths(yes_state, yes_open, !continues, ended, expr.span())?;
        self.emit_conditional(
            Operand::Move(selected),
            yes,
            no,
            continues || !ended,
            expr.span(),
        )
    }

    fn test_payload_guard(
        &mut self,
        candidate: &GuardedVariant<'a>,
        parent: &Place,
        selected: &Place,
    ) -> R<(Vec<String>, Stmt)> {
        self.open();
        let views = self.payload_slots(candidate.fields.len());
        for (field, name) in candidate.fields.iter().zip(&views) {
            if field.kind() != K::WildPat {
                self.name_match_binding(*field, name, None)?;
            }
            self.aliases.push(Alias {
                core: name.clone(),
                place: parent.clone(),
                mode: Mode::Shr,
                depth: self.scopes.len(),
                name: self.source_name(name),
                shown: self.source_name(parent.root()),
                at: field.span(),
                lifetime: None,
                temporary: false,
                guard_binding: true,
            });
        }
        self.compute_into(candidate.guard, selected.clone())?;
        self.release(self.scopes.len(), candidate.guard.span(), true)?;
        Ok((views, self.end_branch(false)))
    }
}
