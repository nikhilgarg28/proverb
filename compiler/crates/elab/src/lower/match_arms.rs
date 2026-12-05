//! Each Boolean or enum case evaluates its candidate guards in source order.
//! Every guard sees the state left by the preceding failed guard.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Candidate<'a> {
    pub(super) guard: Option<Node<'a>>,
    pub(super) body: Node<'a>,
}

impl<'a> Lw<'a> {
    pub(super) fn bool_match(
        &mut self,
        expr: Node<'a>,
        scrutinee: Node<'a>,
        dst: Option<Place>,
        returning: bool,
    ) -> R<()> {
        let mut branches: [Vec<Candidate<'a>>; 2] = Default::default();
        let mut names = Vec::new();
        for arm in expr.children().filter(|node| node.kind() == K::MatchArm) {
            let pattern = arm
                .children()
                .find(|n| !n.is_token() && !is_expr_kind(n.kind()))
                .ok_or_else(|| ny(arm.span(), "here", "this Boolean pattern"))?;
            let value = match pattern.kind() {
                K::WildPat => None,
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
                    branch.push(Candidate { guard, body });
                    reachable = true;
                }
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
        let test = self.operand(scrutinee)?;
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
            self.snapshot_scalar(test, CTy::Bool);
            let (body, _) = self.guarded_candidates(yes, dst, returning, expr.span())?;
            self.emit(body);
            return Ok(());
        }
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let (yes, yes_ended) = self.guarded_candidates(yes, dst.clone(), returning, expr.span())?;
        let yes_state = std::mem::replace(&mut self.deferred, before);
        let yes_open = std::mem::replace(&mut self.opened, opened);
        let (no, no_ended) = self.guarded_candidates(no, dst, returning, expr.span())?;
        self.join_match_paths(yes_state, yes_open, yes_ended, no_ended, expr.span())?;
        if !names.is_empty() {
            self.proof_event(ProofEvent::MatchNames(names), expr.span())?;
        }
        self.emit_conditional(test, yes, no, !yes_ended || !no_ended, expr.span())
    }

    pub(super) fn guarded_candidates(
        &mut self,
        arms: &[Candidate<'a>],
        dst: Option<Place>,
        returning: bool,
        at: Span,
    ) -> R<(Stmt, bool)> {
        let Some((arm, rest)) = arms.split_first() else {
            return Err(ny(at, "no fallback arm", "a non-exhaustive match"));
        };
        self.open();
        let ended = if let Some(guard) = arm.guard {
            // Fork after evaluating the guard so that both outcomes inherit its effects.
            let test = self.operand(guard)?;
            self.settle();
            let before = self.deferred.clone();
            let opened = self.opened.clone();
            let (yes, yes_ended) = self.match_result(arm.body, dst.clone(), returning)?;
            let yes_state = std::mem::replace(&mut self.deferred, before);
            let yes_open = std::mem::replace(&mut self.opened, opened);
            let (no, no_ended) = self.guarded_candidates(rest, dst, returning, at)?;
            self.join_match_paths(yes_state, yes_open, yes_ended, no_ended, at)?;
            self.emit_conditional(test, yes, no, !yes_ended || !no_ended, guard.span())?;
            yes_ended && no_ended
        } else {
            let (body, ended) = self.match_result(arm.body, dst, returning)?;
            self.emit(body);
            ended
        };
        Ok((self.end_branch(ended), ended))
    }

    fn match_result(
        &mut self,
        body: Node<'a>,
        dst: Option<Place>,
        returning: bool,
    ) -> R<(Stmt, bool)> {
        if !returning {
            return self.branch(body, dst);
        }
        self.open();
        self.return_expr(body)?;
        Ok((self.end_branch(true), true))
    }

    fn join_match_paths(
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
