//! Dispatch once, then test candidate guards in source order for the captured tag.
//! By-value matches bind each payload once. A tag-only borrowed match inspects the place.
use super::*;
use match_arms::Candidate;

struct VariantPath<'a> {
    binds: Vec<String>,
    candidates: Vec<Candidate<'a>>,
}

fn arm_pattern(arm: Node<'_>) -> Option<Node<'_>> {
    arm.children()
        .find(|n| !n.is_token() && !is_expr_kind(n.kind()))
}

pub(super) enum Subject {
    Value(Operand),
    Borrow(Mode, Place),
    MoveBound(Place, Ty, Span),
}

fn tag_pattern(pat: Node<'_>) -> bool {
    matches!(
        pat.kind(),
        K::WildPat | K::IdentPat | K::PathPat | K::TupleStructPat
    ) && pat
        .children()
        .filter(|n| !n.is_token())
        .all(|n| n.kind() == K::WildPat)
}

/// Each binding arm of a value match moves the subject separately. An arm's
/// proof name refers to the captured model and never moves the value.
pub(super) fn tag_arm(arm: Node<'_>) -> bool {
    arm_pattern(arm).is_some_and(tag_pattern)
}

/// The legacy path for a named fieldless arm is covered by the existing
/// Ticket acceptance fixture; its consumption rule is under owner review.
pub(super) fn names_fieldless_variant(arm: Node<'_>) -> bool {
    arm_pattern(arm)
        .is_some_and(|pat| pat.kind() != K::WildPat && pat.children().all(|child| child.is_token()))
}

impl<'a> Lw<'a> {
    pub(super) fn ordered_enum_match(
        &mut self,
        expr: Node<'a>,
        subject: Subject,
        id: proverb_resolve::ItemId,
        dst: Option<Place>,
        returning: bool,
    ) -> R<()> {
        let adt = &self.checked.sigs.adts[&id];
        let borrowed = matches!(subject, Subject::Borrow(..));
        let mut paths: Vec<_> = adt
            .variants
            .iter()
            .map(|_| VariantPath {
                binds: vec![],
                candidates: vec![],
            })
            .collect();
        let mut names_by_variant = Vec::new();
        for arm in expr.children().filter(|c| c.kind() == K::MatchArm) {
            let pattern =
                arm_pattern(arm).ok_or_else(|| ny(arm.span(), "here", "this enum pattern"))?;
            let args = exprs(arm);
            let (guard, body) = match args.as_slice() {
                [body] => (None, *body),
                [guard, body] => (Some(*guard), *body),
                _ => return Err(ny(arm.span(), "here", "this enum arm")),
            };
            let selected = if pattern.kind() == K::WildPat {
                None
            } else {
                let tag = pattern
                    .children()
                    .take_while(|c| c.kind() != K::LParen)
                    .filter(|c| c.kind() == K::Ident)
                    .last();
                let Some(Def::Variant(owner, index)) = tag.and_then(|t| self.def(t)) else {
                    return Err(ny(
                        pattern.span(),
                        "here",
                        "a guarded arm with this pattern",
                    ));
                };
                if owner != id {
                    return Err(ny(pattern.span(), "here", "a variant of another enum"));
                }
                Some(index as usize)
            };
            let mut reached = false;
            let indices = selected.map_or(0..paths.len(), |index| index..index + 1);
            for idx in indices {
                let path = &mut paths[idx];
                if path.candidates.last().is_some_and(|c| c.guard.is_none()) {
                    continue;
                }
                reached = true;
                let variant = &adt.variants[idx];
                let extract = match subject {
                    Subject::Value(_) => true,
                    Subject::Borrow(..) => false,
                    Subject::MoveBound(..) => !tag_pattern(pattern),
                };
                if extract && path.candidates.is_empty() {
                    for _ in &variant.payload {
                        let bind = format!("$match payload {}", self.next);
                        self.next += 1;
                        self.taken.insert(bind.clone());
                        path.binds.push(bind);
                    }
                }
                if selected.is_some() {
                    let fields = pattern
                        .children()
                        .filter(|p| !p.is_token())
                        .collect::<Vec<_>>();
                    if fields.len() != variant.payload.len() {
                        return Err(ny(pattern.span(), "here", "this variant payload pattern"));
                    }
                    if borrowed && fields.iter().any(|p| p.kind() != K::WildPat) {
                        return Err(ny(
                            pattern.span(),
                            "here",
                            "a borrowed enum payload alias or nested pattern",
                        ));
                    }
                    for (pat, slot) in fields.into_iter().zip(&path.binds) {
                        match pat.kind() {
                            K::WildPat => {}
                            K::IdentPat => {
                                let name = crate::pattern_binding(self.resolved, self.file, pat)
                                    .ok_or_else(|| {
                                        ny(
                                            pat.span(),
                                            "here",
                                            "a nested constant or constructor pattern",
                                        )
                                    })?;
                                self.names.insert(name.index(), slot.clone());
                                self.shown.insert(slot.clone(), name.text(self.text).into());
                            }
                            _ => {
                                return Err(ny(
                                    pat.span(),
                                    "here",
                                    "a nested guarded enum pattern",
                                ));
                            }
                        }
                    }
                }
                if let Some(name) = arm.child(K::Ident) {
                    if selected.is_none() {
                        return Err(ny(
                            pattern.span(),
                            "here",
                            "a named proof on a wildcard enum pattern",
                        ));
                    }
                    names_by_variant.push((variant.name.clone(), name.index()));
                }
                path.candidates.push(Candidate { guard, body });
            }
            if !reached {
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &[arm])?;
            }
        }
        self.settle();
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let mut states = Vec::new();
        let mut opens = Vec::new();
        let mut cases = Vec::new();
        for (variant, path) in adt.variants.iter().zip(paths) {
            self.open();
            if let Subject::MoveBound(place, ty, at) = &subject
                && !path.binds.is_empty()
            {
                self.place_operand(place.clone(), *ty, *at)?;
            }
            self.scopes
                .last_mut()
                .expect("open")
                .extend(path.binds.iter().cloned());
            let (body, ended) =
                self.guarded_candidates(&path.candidates, dst.clone(), returning, expr.span())?;
            self.emit(body);
            let body = self.end_branch(ended);
            let state = std::mem::replace(&mut self.deferred, before.clone());
            let open = std::mem::replace(&mut self.opened, opened.clone());
            if !ended {
                states.push(state);
                opens.push(open);
            }
            cases.push(Arm {
                variant: variant.name.clone(),
                binds: path.binds,
                body,
            });
        }
        let continuing = !states.is_empty();
        self.deferred = meet(states).unwrap_or(before);
        self.opened = self.agree(last_token(expr), opens)?.unwrap_or(opened);
        self.emit_enum_match(
            expr,
            |arms| match subject {
                Subject::Value(value) => Stmt::CaseE(value, arms),
                Subject::Borrow(mode, place) => Stmt::CasePlace(
                    proverb_core::CaseAccess::Borrow(if mode == Mode::Mut {
                        proverb_core::Mode::Mut
                    } else {
                        proverb_core::Mode::Shr
                    }),
                    place,
                    arms,
                ),
                Subject::MoveBound(place, ..) => {
                    Stmt::CasePlace(proverb_core::CaseAccess::MoveBound, place, arms)
                }
            },
            cases,
            names_by_variant,
            continuing,
        )
    }
}
