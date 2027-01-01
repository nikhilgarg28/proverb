//! A match hole denotes a gap between written arms. Neither the guest
//! nor a typed runtime pattern can manufacture that position.
use super::compose::FrameResult;
use super::*;

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct ArmHole {
    pub owner: NodeId,
    pub before: usize,
    pub parameter: LocalId,
}

impl Placer<'_> {
    fn arm(&mut self, c: &mut Copy<'_>, a: &Arm) -> R<Arm> {
        let name = self.bind_opt(c, &a.name)?;
        let pat = self.pat(c, &a.pat)?;
        Ok(Arm {
            pat,
            guard: a.guard.as_ref().map(|g| self.expr(c, g)).transpose()?,
            body: self.expr(c, &a.body)?,
            name,
        })
    }

    pub(super) fn match_arms(
        &mut self,
        c: &mut Copy<'_>,
        e: &Expr,
        input: TyId,
        arms: &[Arm],
    ) -> R<Vec<Arm>> {
        let mut out = Vec::with_capacity(arms.len());
        let mut coverage = None;
        let mut written = arms.iter();
        let mut pos = 0;
        for hole in c.arm_holes.iter().filter(|h| h.owner == e.node) {
            self.has_arm_gap = true;
            if hole.before < pos || hole.before > arms.len() {
                return self.refuse("invalid arm position");
            }
            for a in written.by_ref().take(hole.before - pos) {
                out.push(self.arm(c, a)?);
            }
            pos = hole.before;
            let Some(&Argument::Computed(plan, index, depth)) = c.arguments.get(&hole.parameter.0)
            else {
                return self.refuse("expected a computed arm sequence");
            };
            if depth >= 64 {
                return self.refuse("placement nesting budget exhausted");
            }
            let input = self.ty(c, input)?;
            let output = self.expression_type(c, e)?;
            let snapshot = match self.t.tys.get(input.0 as usize) {
                Some(Ty::Snap(subject)) => Some(*subject),
                _ => None,
            };
            let variants = plan
                .variants
                .filter(|(ty, _)| *ty == snapshot.unwrap_or(input))
                .map(|(_, vs)| vs);
            if snapshot.is_some() && variants.is_none() {
                return self.refuse("a snapshot arm list needs the subject's variant layout");
            }
            if let Some(vs) = variants
                && coverage.is_none()
            {
                self.remaining = self
                    .remaining
                    .checked_sub(vs.len())
                    .ok_or_else(|| NotPlaced {
                        node: self.at,
                        what: "variant coverage exceeds placement budget".into(),
                    })?;
                coverage = Some(vec![false; vs.len()]);
            }
            let mut sequence = Sequence::new(index);
            let read = |at| match plan.get(at)? {
                Application::Statements([]) => Some(Piece::Empty),
                Application::Statements([l, r]) => Some(Piece::Append(*l, *r)),
                Application::Arms {
                    entries, patterns, ..
                } => Some(Piece::One((at, *entries, *patterns))),
                _ => None,
            };
            loop {
                let (at, entries, patterns) = match sequence.next_piece(&mut self.remaining, read) {
                    Ok(None) => break,
                    Ok(Some(v)) => v,
                    Err(SequenceError::Invalid) => return self.refuse("invalid arm sequence"),
                    Err(SequenceError::Exhausted) => {
                        return self.refuse("arm sequence exceeds placement budget");
                    }
                };
                // A proof arm has its own term table. Preserve its actual
                // proposition for the enclosing method's proof checker.
                let proof = snapshot.is_some()
                    && plan.method.is_some()
                    && matches!(self.t.tys.get(output.0 as usize), Some(Ty::Proof(_)));
                let expected = if proof {
                    FrameResult::Proof
                } else {
                    FrameResult::Exact(output)
                };
                let (mut frame, _) = self.quote_scope(plan, at, expected, depth, Some(c))?;
                for entry in entries {
                    let mark = self.bindings.as_ref().map_or(0, |b| b.mark());
                    let mut replacement = None;
                    if let Some((_, slot)) =
                        patterns.iter().find(|(node, _)| *node == entry.pat.node)
                    {
                        let Some(Argument::Computed(origin, id, _)) = frame.arguments.get(&slot.0)
                        else {
                            return self.refuse("missing a variant pattern operand");
                        };
                        let Some(Application::Binding { variant, arity }) = origin.get(*id) else {
                            return self.refuse("expected a variant binding");
                        };
                        let Some((name, types)) = variants.and_then(|vs| vs.get(*variant as usize))
                        else {
                            return self.refuse("variant pattern does not belong to the scrutinee");
                        };
                        if types.len() != *arity as usize {
                            return self.refuse("variant payload does not match its declaration");
                        }
                        if entry.guard.is_none()
                            && let Some(covered) = &mut coverage
                            && std::mem::replace(&mut covered[*variant as usize], true)
                        {
                            return self.refuse("duplicate unguarded variant pattern");
                        }
                        self.remaining =
                            self.remaining
                                .checked_sub(types.len())
                                .ok_or_else(|| NotPlaced {
                                    node: self.at,
                                    what: "variant pattern exceeds placement budget".into(),
                                })?;
                        let node = self.node(&frame, entry.pat.node);
                        let mut fields = Vec::with_capacity(types.len());
                        for (slot, &ty) in types.iter().enumerate() {
                            // The guest allocates each pack immediately after its
                            // binding. Validate both links before entering scope.
                            let Some(handle) =
                                id.checked_add(1).and_then(|n| n.checked_add(slot as u32))
                            else {
                                return self.refuse("invalid payload handle");
                            };
                            if !matches!(origin.get(handle),Some(Application::Payload{binding,field}) if binding==id && *field as usize==slot)
                            {
                                return self.refuse("invalid variant payload origin");
                            }
                            let (ty, mode) = if snapshot.is_some() {
                                (self.t.ty(Ty::Snap(ty)), BindMode::ByValue)
                            } else {
                                (ty, BindMode::ByRef)
                            };
                            let local = self.t.local(LocalDecl {
                                opaque_linear: false,
                                name: format!("$payload{slot}"),
                                ty,
                                mutable: false,
                                node,
                            });
                            self.bindings
                                .get_or_insert_with(Default::default)
                                .push(handle, local);
                            fields.push(Pat {
                                node,
                                ty,
                                kind: PatKind::Bind {
                                    local,
                                    mode,
                                    sub: None,
                                },
                            });
                        }
                        replacement = Some(Pat {
                            node,
                            ty: input,
                            kind: PatKind::Variant {
                                variant: name.clone(),
                                fields,
                            },
                        });
                    }
                    // At definition an all-spliced match has no arm from
                    // which to infer its result. Check each inserted body
                    // against the enclosing result during recursive placement.
                    frame.arm_result = (matches!(&entry.body.kind, ExprKind::Match { arms, .. } if arms.is_empty())
                        && frame.arm_holes.iter().any(|h| h.owner == entry.body.node))
                        .then_some((entry.body.node, output));
                    let before = self.copied_givings;
                    let mut placed = self.arm(&mut frame, entry)?;
                    self.has_proof_arm |= self.copied_givings != before;
                    if let Some(bindings) = self.bindings.as_mut() {
                        bindings.restore(mark);
                    }
                    if let Some(pattern) = replacement {
                        placed.pat = pattern;
                    }
                    // A wildcard has no binders or input constraint. The
                    // enclosing match supplies its type even in a list
                    // made entirely of wildcards.
                    if matches!(placed.pat.kind, PatKind::Wild) {
                        placed.pat.ty = input;
                    } else if placed.pat.ty != input {
                        return self.refuse("arm pattern does not match the scrutinee type");
                    }
                    if placed.body.ty != output
                        && !(proof
                            && matches!(
                                self.t.tys.get(placed.body.ty.0 as usize),
                                Some(Ty::Proof(_))
                            ))
                        && !matches!(self.t.tys.get(placed.body.ty.0 as usize), Some(Ty::Never))
                    {
                        return self.refuse("arm value does not match the result type");
                    }
                    out.push(placed);
                }
            }
        }
        for a in written {
            out.push(self.arm(c, a)?);
        }
        if coverage.is_some_and(|seen| seen.contains(&false))
            && !out
                .iter()
                .any(|a| a.guard.is_none() && matches!(a.pat.kind, PatKind::Wild))
        {
            return self.refuse("generated match does not cover every variant");
        }
        Ok(out)
    }
}

/// After filling every arm gap, every path must return its evidence
/// with its own value. Keep it inside the branch that binds its locals.
/// The enclosing composition accounts for all Giving nodes, so a proof
/// in a guard or an intermediate value cannot supply a return.
pub(super) fn arm_returns(
    e: &mut Expr,
    count: usize,
    never: TyId,
    exits: &mut usize,
    depth: usize,
) -> R<()> {
    use ExprKind as K;
    let node = e.node;
    let bad = || NotPlaced {
        node,
        what: "expected a written proof for each guarantee on every arm".into(),
    };
    if depth >= 128 {
        return Err(NotPlaced {
            node,
            what: "generated proof arms exceed placement depth".into(),
        });
    }
    let mut visit = |v: &mut Expr| arm_returns(v, count, never, exits, depth + 1);
    match &mut e.kind {
        K::Block(block) => visit(block.tail.as_deref_mut().ok_or_else(bad)?)?,
        K::Match { arms, .. } => {
            for arm in arms {
                visit(&mut arm.body)?;
            }
        }
        K::If { then, els, .. } | K::IfLet { then, els, .. } => {
            visit(then.tail.as_deref_mut().ok_or_else(bad)?)?;
            visit(els.as_deref_mut().ok_or_else(bad)?)?;
        }
        K::Return(Some(v)) if matches!(v.kind, K::Giving { .. }) => {
            if let K::Giving { entries, .. } = &v.kind {
                if entries.len() != count || !entries.iter().all(|e| matches!(e, Entry::Given(_))) {
                    return Err(bad());
                }
                *exits += 1;
            }
        }
        K::Giving { entries, .. } => {
            if entries.len() != count || !entries.iter().all(|e| matches!(e, Entry::Given(_))) {
                return Err(bad());
            }
            *exits += 1;
            let value = std::mem::replace(
                e,
                Expr {
                    node,
                    role: Role::Runtime,
                    ty: never,
                    kind: K::Return(None),
                },
            );
            e.kind = K::Return(Some(Box::new(value)));
        }
        _ => return Err(bad()),
    }
    Ok(())
}
