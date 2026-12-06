//! Each Boolean or enum case evaluates its candidate guards in source order.
//! Every guard sees the state left by the preceding failed guard.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Candidate<'a> {
    pub(super) guard: Option<Node<'a>>,
    pub(super) body: Node<'a>,
    pub(super) payload_pattern: Option<Node<'a>>,
}

impl<'a> Candidate<'a> {
    pub(super) fn new(guard: Option<Node<'a>>, body: Node<'a>) -> Self {
        Self {
            guard,
            body,
            payload_pattern: None,
        }
    }
}

#[derive(Clone)]
pub(super) struct ArmBorrow<'a> {
    name: Node<'a>,
    reference: Node<'a>,
    subject: Node<'a>,
    place: Place,
    core: String,
}

#[derive(Clone)]
pub(super) enum GuardBinding {
    Copy {
        local: String,
        slot: String,
        ty: CTy,
    },
    Inspect {
        slot: String,
        name: String,
        at: Span,
    },
}

struct LiteralCase<'a> {
    literal: Operand,
    branch: Vec<Candidate<'a>>,
    proof_names: Vec<u32>,
}

#[derive(Clone, Copy)]
enum ArmExit {
    Assign,
    Return,
    /// A successful arm returns. If all guards fail, resume at the common tail.
    ReturnOrContinue,
}

impl ArmExit {
    fn from_returning(returning: bool) -> Self {
        if returning {
            Self::Return
        } else {
            Self::Assign
        }
    }
}

fn common_suffix(a: &[Candidate<'_>], b: &[Candidate<'_>]) -> usize {
    a.iter()
        .rev()
        .zip(b.iter().rev())
        .take_while(|(x, y)| x.body.index() == y.body.index())
        .count()
}

/// Extract a suffix that multiple literal paths and the default path would
/// otherwise lower separately. A path ending in its own unconditional arm
/// returns before reaching the suffix.
fn take_common_return_tail<'a>(
    cases: &mut [LiteralCase<'a>],
    fallback: &mut Vec<Candidate<'a>>,
) -> Vec<Candidate<'a>> {
    let Some(last) = fallback.last().filter(|last| last.guard.is_none()) else {
        return Vec::new();
    };
    let last_body = last.body.index();
    let reaches_tail = |case: &LiteralCase<'a>| {
        case.branch
            .last()
            .is_some_and(|arm| arm.body.index() == last_body)
    };
    let common = cases
        .iter()
        .filter(|case| reaches_tail(case))
        .map(|case| common_suffix(&case.branch, fallback))
        .min()
        .unwrap_or(0);
    if common == 0 {
        return Vec::new();
    }
    for case in cases.iter_mut().filter(|case| reaches_tail(case)) {
        case.branch.truncate(case.branch.len() - common);
    }
    fallback.split_off(fallback.len() - common)
}

impl<'a> Lw<'a> {
    /// Literal and wildcard patterns introduce no payload aliases. Check
    /// the requested source borrow before reading the Copy discriminant.
    fn scalar_match_operand(&mut self, scrutinee: Node<'a>) -> R<Operand> {
        if scrutinee.kind() != K::RefExpr {
            return self.operand(scrutinee);
        }
        let mode = if scrutinee.child(K::Mut).is_some() {
            Mode::Mut
        } else {
            Mode::Shr
        };
        let subject = first_expr(scrutinee)
            .ok_or_else(|| ny(scrutinee.span(), "expected a place", "this borrowed match"))?;
        Ok(Operand::Copy(self.borrowed_argument_place(subject, mode)?))
    }

    pub(super) fn guard_uses_binding(&self, guard: Node<'_>, name: Node<'_>) -> bool {
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        let start = uses.partition_point(|u| u.at < guard.index());
        uses[start..]
            .iter()
            .take_while(|u| u.at < guard.end_index())
            .any(|u| matches!(u.def, Def::Local(local) if local.decl == name.index()))
    }

    pub(super) fn name_match_binding(
        &mut self,
        pat: Node<'_>,
        slot: &str,
        guard: Option<Node<'_>>,
    ) -> R<()> {
        let name = crate::pattern_binding(self.resolved, self.file, pat).ok_or_else(|| {
            ny(
                pat.span(),
                "here",
                "a nested constant or constructor pattern",
            )
        })?;
        if let Some(guard) = guard
            && self.guard_uses_binding(guard, name)
        {
            let ty = self
                .body
                .locals
                .get(&name.index())
                .ok_or_else(|| ny(pat.span(), "here", "this guarded binding's type"))?
                .ty;
            if !self.tys.copy(ty) {
                self.guard_bindings
                    .entry(guard.index())
                    .or_default()
                    .push(GuardBinding::Inspect {
                        slot: slot.to_owned(),
                        name: name.text(self.text).to_owned(),
                        at: name.span(),
                    });
            } else if pat.child(K::Mut).is_some() {
                let ty = self.core_ty(ty, pat.span())?;
                let local = self.declare(name.index(), name.text(self.text));
                self.guard_bindings
                    .entry(guard.index())
                    .or_default()
                    .push(GuardBinding::Copy {
                        local,
                        slot: slot.to_owned(),
                        ty,
                    });
                return Ok(());
            }
        }
        self.names.insert(name.index(), slot.to_owned());
        self.shown
            .insert(slot.to_owned(), name.text(self.text).into());
        Ok(())
    }

    fn name_payload_borrows(&mut self, pattern: Node<'_>, ancestors: usize) {
        let Some(name) = crate::pattern_binding(self.resolved, self.file, pattern) else {
            for field in pattern.children().filter(|node| !node.is_token()) {
                self.name_payload_borrows(field, ancestors + 1);
            }
            return;
        };
        let Some(mut position) = self
            .names
            .get(&name.index())
            .and_then(|slot| self.aliases.iter().position(|alias| &alias.core == slot))
        else {
            return;
        };
        for remaining in (0..=ancestors).rev() {
            let alias = &mut self.aliases[position];
            alias.name = name.text(self.text).to_owned();
            alias.at = name.span();
            if remaining == 0 {
                break;
            }
            let parent = self.aliases[position].place.root();
            let Some(outer) = self.aliases[..position]
                .iter()
                .rposition(|alias| alias.core == parent)
            else {
                break;
            };
            position = outer;
        }
    }

    /// A binding of the whole borrowed subject is a lexical place alias. It
    /// needs no discriminant, and its hold survives until the arm exits.
    pub(super) fn irrefutable_borrow_arm(
        &mut self,
        expression: Node<'a>,
        scrutinee: Node<'a>,
        dst: Option<Place>,
        returning: bool,
    ) -> R<bool> {
        let mut arms = expression.children().filter(|n| n.kind() == K::MatchArm);
        let Some(arm) = arms.next() else {
            return Ok(false);
        };
        if arm.child(K::If).is_some() || arm.child(K::Ident).is_some() {
            return Ok(false);
        }
        let Some(pattern) = arm.child(K::IdentPat) else {
            return Ok(false);
        };
        if crate::pattern_binding(self.resolved, self.file, pattern).is_none() {
            return Ok(false);
        }
        for later in arms {
            reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &[later])?;
        }
        let body =
            first_expr(arm).ok_or_else(|| ny(arm.span(), "expected a body", "this match arm"))?;
        self.open();
        self.bind_alias(pattern, scrutinee)?;
        let (result, ended) = self.match_result(body, dst, returning)?;
        self.emit(result);
        if !ended {
            self.release(self.scopes.len(), last_token(arm), true)?;
        }
        let block = self.end_branch(ended);
        self.emit(block);
        Ok(true)
    }

    fn scalar_bindings(
        &mut self,
        bindings: Vec<(Node<'a>, Candidate<'a>)>,
        scrutinee: Node<'a>,
        input: &Operand,
        saved: &str,
    ) -> R<()> {
        for (pattern, candidate) in bindings {
            if scrutinee.kind() != K::RefExpr {
                self.name_match_binding(pattern, saved, candidate.guard)?;
                continue;
            }
            let name = pattern.child(K::Ident).expect("resolved pattern binding");
            let subject = first_expr(scrutinee).expect("checked match scrutinee");
            let place = match input {
                Operand::Copy(place @ Place::Loc(_)) if subject.kind() == K::PathExpr => place,
                // index_place already saved a dynamic index in a fresh temporary.
                Operand::Copy(place @ Place::Elem(proverb_core::Root::Loc(_), _))
                    if subject.kind() == K::IndexExpr
                        && first_expr(subject).is_some_and(|base| base.kind() == K::PathExpr) =>
                {
                    place
                }
                Operand::Copy(place @ Place::Field(..))
                    if subject.kind() == K::FieldExpr
                        && first_expr(subject).is_some_and(|base| base.kind() == K::PathExpr) =>
                {
                    place
                }
                _ => {
                    return Err(ny(
                        subject.span(),
                        "here",
                        "an ordered binding through this projected or temporary borrow",
                    ));
                }
            };
            // Every decision-tree occurrence of this source arm uses the same
            // lexical name and the place evaluated at match entry.
            let core = self.declare(name.index(), name.text(self.text));
            self.borrowed_arms.insert(
                candidate.body.index(),
                ArmBorrow {
                    name,
                    reference: scrutinee,
                    subject,
                    place: place.clone(),
                    core,
                },
            );
        }
        Ok(())
    }

    pub(super) fn bool_match(
        &mut self,
        expr: Node<'a>,
        scrutinee: Node<'a>,
        dst: Option<Place>,
        returning: bool,
    ) -> R<()> {
        let mut branches: [Vec<Candidate<'a>>; 2] = Default::default();
        let mut names = Vec::new();
        let mut bindings = Vec::new();
        for arm in expr.children().filter(|node| node.kind() == K::MatchArm) {
            let pattern = arm
                .children()
                .find(|n| !n.is_token() && !is_expr_kind(n.kind()))
                .ok_or_else(|| ny(arm.span(), "here", "this Boolean pattern"))?;
            let value = match pattern.kind() {
                K::WildPat => None,
                K::IdentPat
                    if crate::pattern_binding(self.resolved, self.file, pattern).is_some() =>
                {
                    None
                }
                K::LitPat if pattern.child(K::True).is_some() => Some(true),
                K::LitPat if pattern.child(K::False).is_some() => Some(false),
                _ => return Err(ny(pattern.span(), "here", "this Boolean pattern")),
            };
            let expressions = exprs(arm);
            let (guard, body) = match expressions.as_slice() {
                [body] => (None, *body),
                [guard, body] => (Some(*guard), *body),
                _ => return Err(ny(arm.span(), "here", "this Boolean arm")),
            };
            let mut reachable = false;
            for (index, branch) in branches.iter_mut().enumerate() {
                if value.is_none_or(|v| v == (index == 1))
                    && branch.last().is_none_or(|prior| prior.guard.is_some())
                {
                    branch.push(Candidate::new(guard, body));
                    reachable = true;
                }
            }
            if reachable && pattern.kind() == K::IdentPat {
                bindings.push((pattern, Candidate::new(guard, body)));
            }
            if let Some(name) = arm.child(K::Ident) {
                let Some(tag) = value else {
                    return Err(ny(
                        pattern.span(),
                        "here",
                        "a proof name on a wildcard Boolean arm",
                    ));
                };
                if reachable {
                    names.push((tag.to_string(), name.index()));
                }
            }
            if !reachable {
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &[arm])?;
            }
        }
        let test = self.scalar_match_operand(scrutinee)?;
        let captured = !bindings.is_empty() || scrutinee.kind() == K::RefExpr;
        let test = if !bindings.is_empty() {
            let saved = self.temp(CTy::Bool);
            self.scalar_bindings(bindings, scrutinee, &test, &saved)?;
            self.emit(Stmt::Assign(Place::Loc(saved.clone()), RVal::Use(test)));
            Operand::Copy(Place::Loc(saved))
        } else if scrutinee.kind() == K::RefExpr {
            self.snapshot_scalar(test, CTy::Bool)
        } else {
            test
        };
        self.settle();
        let [no, yes] = &branches;
        if yes.len() == no.len()
            && yes
                .iter()
                .zip(no)
                .all(|(a, b)| a.body.index() == b.body.index())
        {
            // A wildcard still reads its scrutinee, including initialization
            // checks on a local. Emit the common source body only once.
            if !captured {
                self.snapshot_scalar(test, CTy::Bool);
            }
            let (body, _) = self.guarded_candidates(yes, dst, returning, expr.span())?;
            self.emit(body);
            return Ok(());
        }
        let common = if returning && yes.last().is_some_and(|arm| arm.guard.is_none()) {
            common_suffix(yes, no)
        } else {
            0
        };
        let (yes, tail) = yes.split_at(yes.len() - common);
        let no = &no[..no.len() - common];
        let exit = if tail.is_empty() {
            ArmExit::from_returning(returning)
        } else {
            ArmExit::ReturnOrContinue
        };
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let (yes, yes_ended) = self.candidates_with_exit(yes, dst.clone(), exit, expr.span())?;
        let yes_state = std::mem::replace(&mut self.deferred, before);
        let yes_open = std::mem::replace(&mut self.opened, opened);
        let (no, no_ended) = self.candidates_with_exit(no, dst, exit, expr.span())?;
        self.join_match_paths(yes_state, yes_open, yes_ended, no_ended, expr.span())?;
        if !names.is_empty() {
            self.proof_event(
                ProofEvent::MatchNames(PatternNames::Cases(names)),
                expr.span(),
            )?;
        }
        self.emit_conditional(test, yes, no, !yes_ended || !no_ended, expr.span())?;
        self.emit_return_tail(tail, expr.span())
    }

    pub(super) fn scalar_match(
        &mut self,
        expr: Node<'a>,
        scrutinee: Node<'a>,
        ty: Ty,
        dst: Option<Place>,
        returning: bool,
    ) -> R<()> {
        // Each distinct literal has its own ordered sequence of guards. A
        // wildcard joins every unfinished sequence, including the fallback.
        let mut cases: Vec<LiteralCase<'a>> = Vec::new();
        let mut fallback = Vec::new();
        let mut bindings = Vec::new();
        let open = |branch: &[Candidate<'a>]| branch.last().is_none_or(|arm| arm.guard.is_some());
        for arm in expr.children().filter(|node| node.kind() == K::MatchArm) {
            let pattern = arm
                .children()
                .find(|n| !n.is_token() && !is_expr_kind(n.kind()))
                .ok_or_else(|| ny(arm.span(), "here", "this scalar pattern"))?;
            if !open(&fallback) {
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &[arm])?;
                continue;
            }
            let name = arm.child(K::Ident).map(|n| n.index());
            let parts = exprs(arm);
            let candidate = match parts.as_slice() {
                [body] => Candidate::new(None, *body),
                [guard, body] => Candidate::new(Some(*guard), *body),
                _ => return Err(ny(arm.span(), "here", "this scalar arm")),
            };
            let binding = crate::pattern_binding(self.resolved, self.file, pattern).is_some();
            if binding || pattern.kind() == K::WildPat {
                if binding {
                    bindings.push((pattern, candidate));
                }
                if name.is_some() {
                    return Err(ny(
                        pattern.span(),
                        "here",
                        "a named proof on a wildcard scalar arm",
                    ));
                }
                for case in &mut cases {
                    if open(&case.branch) {
                        case.branch.push(candidate);
                    }
                }
                fallback.push(candidate);
                continue;
            }
            let literal = match (pattern.kind(), self.tys.kind(ty), pattern.child(K::Int)) {
                (K::LitPat, Kind::Int(t), Some(token)) => {
                    self.integer_literal_operand(token, t, pattern.child(K::Minus).is_some())?
                }
                (K::LitPat, _, _) if pattern.child(K::Char).is_some() => self.literal(pattern)?,
                _ => return Err(ny(pattern.span(), "here", "this scalar pattern")),
            };
            if let Some(case) = cases.iter_mut().find(|case| case.literal == literal) {
                if open(&case.branch) {
                    case.branch.push(candidate);
                    case.proof_names.extend(name);
                } else {
                    reject_unvisited_proofs(
                        self.resolved,
                        self.checked,
                        self.body,
                        self.file,
                        &[arm],
                    )?;
                }
            } else {
                let mut branch = fallback.clone();
                branch.push(candidate);
                cases.push(LiteralCase {
                    literal,
                    branch,
                    proof_names: name.into_iter().collect(),
                });
            }
        }
        let input = self.scalar_match_operand(scrutinee)?;
        let saved = self.temp(self.core_ty(ty, scrutinee.span())?);
        self.scalar_bindings(bindings, scrutinee, &input, &saved)?;
        self.emit(Stmt::Assign(Place::Loc(saved.clone()), RVal::Use(input)));
        self.settle();
        let shared = if returning {
            take_common_return_tail(&mut cases, &mut fallback)
        } else {
            Vec::new()
        };
        let exit = if shared.is_empty() {
            ArmExit::from_returning(returning)
        } else {
            ArmExit::ReturnOrContinue
        };
        let (body, _) = self.scalar_cases(&saved, &cases, &fallback, dst, exit, expr.span())?;
        self.emit(body);
        self.emit_return_tail(&shared, expr.span())
    }

    fn emit_return_tail(&mut self, shared: &[Candidate<'a>], at: Span) -> R<()> {
        if !shared.is_empty() {
            let (tail, _) = self.guarded_candidates(shared, None, true, at)?;
            self.emit(tail);
        }
        Ok(())
    }

    fn scalar_cases(
        &mut self,
        saved: &str,
        cases: &[LiteralCase<'a>],
        fallback: &[Candidate<'a>],
        dst: Option<Place>,
        exit: ArmExit,
        at: Span,
    ) -> R<(Stmt, bool)> {
        let Some((case, rest)) = cases.split_first() else {
            return self.candidates_with_exit(fallback, dst, exit, at);
        };
        self.open();
        let test = Place::Loc(self.temp(CTy::Bool));
        self.emit(Stmt::Assign(
            test.clone(),
            RVal::Prim(
                "eq".into(),
                Operand::Copy(Place::Loc(saved.into())),
                case.literal.clone(),
            ),
        ));
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let (yes, yes_ended) = self.candidates_with_exit(&case.branch, dst.clone(), exit, at)?;
        let yes_state = std::mem::replace(&mut self.deferred, before);
        let yes_open = std::mem::replace(&mut self.opened, opened);
        let (no, no_ended) = self.scalar_cases(saved, rest, fallback, dst, exit, at)?;
        self.join_match_paths(yes_state, yes_open, yes_ended, no_ended, at)?;
        let ended = yes_ended && no_ended;
        if !case.proof_names.is_empty() {
            self.proof_event(
                ProofEvent::MatchNames(PatternNames::ScalarEquality(case.proof_names.clone())),
                at,
            )?;
        }
        self.emit_conditional(Operand::Move(test), yes, no, !ended, at)?;
        Ok((self.end_branch(ended), ended))
    }

    fn release_arm_borrow(&mut self, index: usize, at: Span) -> R<()> {
        let depth = self.aliases[index].depth;
        self.release_alias(index, at, true)?;
        self.settle_within(depth);
        Ok(())
    }

    pub(super) fn guarded_candidates(
        &mut self,
        arms: &[Candidate<'a>],
        dst: Option<Place>,
        returning: bool,
        at: Span,
    ) -> R<(Stmt, bool)> {
        self.candidates_with_exit(arms, dst, ArmExit::from_returning(returning), at)
    }

    fn candidates_with_exit(
        &mut self,
        arms: &[Candidate<'a>],
        dst: Option<Place>,
        exit: ArmExit,
        at: Span,
    ) -> R<(Stmt, bool)> {
        self.candidates_while_held(arms, dst, exit, at, None)
    }

    pub(super) fn mutable_payload_candidates(
        &mut self,
        arms: &[Candidate<'a>],
        dst: Option<Place>,
        returning: bool,
        at: Span,
        depth: usize,
    ) -> R<(Stmt, bool)> {
        self.candidates_while_held(
            arms,
            dst,
            ArmExit::from_returning(returning),
            at,
            Some(depth),
        )
    }

    fn candidates_while_held(
        &mut self,
        arms: &[Candidate<'a>],
        dst: Option<Place>,
        exit: ArmExit,
        at: Span,
        mut payload_depth: Option<usize>,
    ) -> R<(Stmt, bool)> {
        let returning = !matches!(exit, ArmExit::Assign);
        let Some((arm, rest)) = arms.split_first() else {
            if matches!(exit, ArmExit::ReturnOrContinue) {
                return Ok((Stmt::Skip, false));
            }
            return Err(ny(at, "no fallback arm", "a non-exhaustive match"));
        };
        self.open();
        let mut released_aliases = Vec::new();
        if let Some(depth) = payload_depth
            && rest.is_empty()
            && arm
                .payload_pattern
                .is_none_or(|pattern| !self.binds_value(pattern))
        {
            // There is no later payload binding. This final candidate can
            // use the whole parent after releasing the previous candidate.
            self.release(depth, arm.body.span(), true)?;
            released_aliases = self
                .aliases
                .extract_if(.., |alias| alias.depth >= depth)
                .collect();
            payload_depth = None;
        }
        if let Some(pattern) = arm.payload_pattern {
            // The same Core hold serves several candidates for this tag.
            // Point diagnostics at the binding in the current candidate.
            for field in pattern.children().filter(|node| !node.is_token()) {
                self.name_payload_borrows(field, 0);
            }
        }
        self.restore_guard_copies(arm.body)?;
        let borrowed = if let Some(binding) = self.borrowed_arms.get(&arm.body.index()).cloned() {
            let index = self.aliases.len();
            self.hold_source_place(
                binding.name,
                binding.reference,
                binding.subject,
                binding.place,
                binding.core,
            )?;
            Some(index)
        } else {
            None
        };
        let ended = if let Some(guard) = arm.guard {
            // Candidate selection keeps the captured tag. A failed guard
            // keeps writes to outer places and through mutable payload holds.
            let first_hold = self.aliases.len();
            let mut holds = 0;
            if let Some(bindings) = self.guard_bindings.get(&guard.index()).cloned() {
                for binding in bindings {
                    match binding {
                        GuardBinding::Inspect { slot, name, at } => {
                            let core = self.fresh_name();
                            let place = Place::Loc(slot);
                            self.emit(Stmt::Hold(
                                core.clone(),
                                proverb_core::Mode::Shr,
                                place.clone(),
                            ));
                            self.aliases.push(Alias {
                                core,
                                place,
                                mode: Mode::Shr,
                                depth: self.scopes.len(),
                                shown: name.clone(),
                                name,
                                at,
                                lifetime: None,
                                temporary: false,
                                guard_binding: true,
                            });
                            holds += 1;
                        }
                        GuardBinding::Copy { local, slot, ty } => {
                            self.emit(Stmt::Var(local.clone(), ty));
                            self.emit(Stmt::Assign(
                                Place::Loc(local.clone()),
                                RVal::Use(Operand::Copy(Place::Loc(slot))),
                            ));
                            self.scopes.last_mut().expect("candidate scope").push(local);
                        }
                    }
                }
            }
            let test = self.operand(guard)?;
            // The subject belongs to the selected arm once its guard passes.
            // Normal scope cleanup also releases these holds on an early exit.
            for index in (first_hold..first_hold + holds).rev() {
                self.release_alias(index, guard.span(), false)?;
                self.aliases.remove(index);
            }
            self.settle();
            let before = self.deferred.clone();
            let opened = self.opened.clone();
            let (mut yes, yes_ended) = self.match_result(arm.body, dst.clone(), returning)?;
            if let Some(index) = borrowed
                && !yes_ended
            {
                self.open();
                self.emit(yes);
                self.release_arm_borrow(index, arm.body.span())?;
                yes = self.close(false);
            }
            if let Some(depth) = payload_depth
                && !yes_ended
            {
                self.open();
                self.emit(yes);
                self.release(depth, arm.body.span(), true)?;
                yes = self.close(false);
            }
            let yes_state = std::mem::replace(&mut self.deferred, before);
            let yes_open = std::mem::replace(&mut self.opened, opened);
            let (no, no_ended) = if let Some(index) = borrowed {
                self.open();
                self.release_arm_borrow(index, guard.span())?;
                self.aliases.remove(index);
                let (next, ended) = self.candidates_with_exit(rest, dst, exit, at)?;
                self.emit(next);
                (self.close(ended), ended)
            } else {
                self.candidates_while_held(rest, dst, exit, at, payload_depth)?
            };
            self.join_match_paths(yes_state, yes_open, yes_ended, no_ended, at)?;
            self.emit_conditional(test, yes, no, !yes_ended || !no_ended, guard.span())?;
            yes_ended && no_ended
        } else {
            let (body, ended) = self.match_result(arm.body, dst, returning)?;
            self.emit(body);
            if let Some(index) = borrowed
                && !ended
            {
                self.release_arm_borrow(index, arm.body.span())?;
            }
            if let Some(depth) = payload_depth
                && !ended
            {
                self.release(depth, arm.body.span(), true)?;
            }
            ended
        };
        let body = self.end_branch(ended);
        // Later branches start with the original lexical holds.
        self.aliases.extend(released_aliases);
        Ok((body, ended))
    }

    fn match_result(
        &mut self,
        body: Node<'a>,
        dst: Option<Place>,
        returning: bool,
    ) -> R<(Stmt, bool)> {
        if !returning {
            if self.proof_root.is_none() || body.kind() == K::Block {
                return self.branch(body, dst);
            }
            // A single expression is still an arm. Its unnamed call facts
            // leave scope even if dispatch has only one possible successor.
            self.open();
            let entered = self.proof_enter(body)?;
            let (result, ended) = self.branch(body, dst)?;
            self.emit(result);
            self.proof_leave(body, entered, ended)?;
            return Ok((self.close(ended), ended));
        }
        self.open();
        self.return_expr(body)?;
        Ok((self.end_branch(true), true))
    }

    pub(super) fn join_match_paths(
        &mut self,
        yes_state: HashMap<u32, Given>,
        yes_open: Opened,
        yes_ended: bool,
        no_ended: bool,
        at: Span,
    ) -> R<()> {
        if !yes_ended {
            if no_ended {
                self.deferred = yes_state;
                self.opened = yes_open;
            } else {
                self.deferred =
                    meet(vec![yes_state, std::mem::take(&mut self.deferred)]).unwrap_or_default();
                self.opened = self
                    .agree(at, vec![yes_open, self.opened.clone()])?
                    .unwrap_or_default();
            }
        }
        Ok(())
    }
}
