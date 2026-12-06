//! Test the payload by shared borrow. Only the selected binding arm may move its parent.
use super::*;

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
        let arms = || expr.children().filter(|n| n.kind() == K::MatchArm);
        let first = arms().next().ok_or_else(unsupported)?;

        let pattern = arm_pattern(first).ok_or_else(unsupported)?;
        let (_, tag) = self.payload_tag(pattern).ok_or_else(unsupported)?;
        let [guard, body] = exprs(first)[..] else {
            return Err(unsupported());
        };
        let fields: Vec<_> = pattern.children().filter(|n| !n.is_token()).collect();
        if arms().skip(1).any(|arm| {
            arm.child(K::If).is_some()
                || names_fieldless_variant(arm)
                || arm.child(K::Ident).is_some()
        }) || first.child(K::Ident).is_some()
            || !fields.iter().any(|p| p.kind() == K::IdentPat)
            || fields.iter().any(|p| {
                p.kind() != K::WildPat
                    && (crate::pattern_binding(self.resolved, self.file, *p).is_none()
                        || p.child(K::Mut).is_some())
            })
        {
            return Err(unsupported());
        }
        let variants = &self.checked.sigs.adts[&owner].variants;
        let selected = Place::Loc(self.temp(CTy::Bool));
        let views = self.payload_slots(fields.len());
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        self.open();
        for (field, name) in fields.iter().zip(&views) {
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
        self.compute_into(guard, selected.clone())?;
        self.release(self.scopes.len(), guard.span(), true)?;
        let mut tested = Some(self.end_branch(false));
        if variants.len() > 1 {
            let guard_state = std::mem::replace(&mut self.deferred, before);
            let guard_open = std::mem::replace(&mut self.opened, opened);
            self.join_match_paths(guard_state, guard_open, false, false, guard.span())?;
        }
        let inspect = variants
            .iter()
            .enumerate()
            .map(|(i, v)| {
                let (binds, body) = if i == tag {
                    (views.clone(), tested.take().expect("one selected variant"))
                } else {
                    (
                        vec![],
                        Stmt::Assign(selected.clone(), RVal::Use(Operand::Bool(false))),
                    )
                };
                Arm {
                    variant: v.name.clone(),
                    binds,
                    body,
                }
            })
            .collect();
        self.emit_enum_match(
            expr,
            |arms| Stmt::CasePlace(proverb_core::CaseAccess::ShareBound, parent.clone(), arms),
            inspect,
            None,
            true,
        )?;

        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let slots = self.payload_slots(fields.len());
        for (field, slot) in fields.iter().zip(&slots) {
            if field.kind() != K::WildPat {
                self.name_match_binding(*field, slot, None)?;
            }
        }
        let subject = || Subject::MoveBound(parent.clone(), Some((ty, pattern.span())));
        let suffix = self.plan_enum_arms(expr, subject(), owner, arguments, arms().skip(1))?;
        let mut paths = suffix.paths.clone();
        paths[tag] = VariantPath {
            binds: slots,
            candidates: vec![Candidate { guard: None, body }],
            ..Default::default()
        };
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
        let (no, ended) = if let Some(last) = arms().nth(1)
            && arms().nth(2).is_none()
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
}
