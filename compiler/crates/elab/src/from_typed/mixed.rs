//! An accessor's result with several parts (`fn.accessor.one`,
//! `fn.accessor.mixed`): places, and beside them owned values, proofs and
//! logical values. Core's function returns the places and one owned value;
//! a proof is an entry of its `gives`, and any other logical part one of its
//! logical results. The source's order of the parts is kept here, for the
//! body that returns them and the pattern that receives them.

use super::*;
use proverb_core::chapter13::kernel as k;

/// What one written part of an accessor's result is in Core.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) enum Part {
    Place,
    /// A part of the owned value returned beside the places.
    Owned,
    /// A logical result, given before the entries of `gives`.
    Logical,
    /// A proof, given after the entries of `gives`.
    Proof,
    /// A proof about what the places hold when the access ends.
    Release,
}

/// One part of what an accessor call that is held yields.
#[derive(Debug, Clone)]
pub(super) enum HeldPart {
    Place(c::Place),
    Owned(c::Place, c::Ty),
    /// A proof or a logical value, by the name the call binds it to.
    Given(String),
    /// A proof the release of the hold gives.
    Release,
}

/// `parts`, or the one part of a result that is a single place, perhaps
/// after logical results.
fn whole_or(parts: &[Part]) -> Vec<Part> {
    if parts.is_empty() {
        vec![Part::Place]
    } else {
        parts.to_vec()
    }
}

/// The place of the owned part `i` in `value`, the name of the owned value.
fn owned_place(value: &str, parts: &[Part], i: usize) -> c::Place {
    let whole = c::Place::Loc {
        x: value.to_string(),
    };
    let owned = |parts: &[Part]| parts.iter().filter(|p| **p == Part::Owned).count();
    if owned(parts) == 1 {
        return whole;
    }
    c::Place::Field {
        p: Box::new(whole),
        f: owned(&parts[..i]).to_string(),
    }
}

/// The place of the part `i` in the hold `x`.
fn yielded_place(x: &str, parts: &[Part], i: usize) -> c::Place {
    let whole = c::Place::Loc { x: x.to_string() };
    let places = |parts: &[Part]| parts.iter().filter(|p| **p == Part::Place).count();
    if places(parts) == 1 {
        return whole;
    }
    c::Place::Field {
        p: Box::new(whole),
        f: places(&parts[..i]).to_string(),
    }
}

/// The local a pattern that takes any value binds it to: `None` within for
/// `_`. `None` for a pattern that takes the value apart.
fn name_of(p: &t::Pat) -> Option<Option<t::LocalId>> {
    match p.kind {
        t::PatKind::Bind {
            local,
            mode: t::BindMode::ByValue,
            sub: None,
        } => Some(Some(local)),
        t::PatKind::Wild => Some(None),
        _ => None,
    }
}

/// Mark each proof among `parts` that the signature `sig` gives at the
/// release: one about what a place holds when the access ends.
pub(super) fn mark_released(st: &Store, parts: &mut [Part], sig: &c::FnSig) {
    let proofs = parts.iter().filter(|p| **p == Part::Proof).count();
    let given = &sig.gives[sig.gives.len().saturating_sub(proofs)..];
    let proofs = parts.iter_mut().filter(|p| **p == Part::Proof);
    for (part, (_, ty)) in proofs.zip(given) {
        if ty.any_var(st, &k::is_final) {
            *part = Part::Release;
        }
    }
}

impl GiveCounts {
    /// How many places an accessor yields.
    pub(super) fn places(&self) -> usize {
        self.parts.iter().filter(|p| **p == Part::Place).count()
    }

    /// Whether an accessor's result has a part that is no place.
    pub(super) fn is_mixed(&self) -> bool {
        self.parts.iter().any(|p| *p != Part::Place)
    }
}

impl Types<'_> {
    /// The proof `proof` used while the access to `place` lasts, though it is
    /// about what the access leaves there.
    pub(super) fn not_released(&self, node: t::NodeId, proof: &str, place: &str) -> Unsupported {
        let message = format!("`{proof}` is not proved until the access to `{place}` ends");
        Unsupported {
            node,
            file: None,
            construct: "a proof used before it holds".into(),
            diagnostic: Some(SourceError {
                file: self.d.file,
                code: crate::codes::OVERLAPS_ALIAS.0,
                message: SourceMessage::Text(message.into()),
                help: format!(
                    "Put the `let` in a block, and use what `{proof}` proves after the block."
                ),
            }),
            internal: false,
        }
    }

    /// The parts of an accessor's result after its leading logical results.
    /// Empty where it is one place. Every proof is a [`Part::Proof`] here:
    /// the Core signature says which are given at the release.
    pub(super) fn accessor_parts(&self, st: &mut Store, f: &t::FnDecl) -> R<Vec<Part>> {
        if f.ret_places.is_empty() && !f.has_borrowed_gives() {
            return Ok(vec![]);
        }
        let node = self.d.node;
        let (contract, modeled): (Vec<_>, Vec<_>) = (
            Bindings::new(self.d, f).contract,
            f.params.iter().map(|p| p.local).collect(),
        );
        let names = local_names(f);
        self.accessor_slots(f)
            .into_iter()
            .map(|(m, ty)| {
                Ok(if m != t::Mode::Val {
                    Part::Place
                } else if t::is_evidence(&self.d.tys, ty) {
                    Part::Proof
                } else {
                    let mut s = logic::Scope::new(&contract, &modeled, &names);
                    match self.ty_in(st, node, ty, Some(&mut s))? {
                        c::Ty::Logical { .. } => Part::Logical,
                        _ => Part::Owned,
                    }
                })
            })
            .collect()
    }

    /// The mode and type of each part, including the borrowed contract outputs.
    pub(super) fn accessor_slots(&self, f: &t::FnDecl) -> Vec<(t::Mode, t::TyId)> {
        let mut slots = if f.ret_places.is_empty() {
            vec![(f.ret_mode, f.ret)]
        } else if let t::Ty::Tuple(tys) = self.d.ty(f.ret) {
            f.ret_places
                .iter()
                .copied()
                .zip(tys.iter().copied())
                .collect()
        } else {
            vec![]
        };
        slots.extend(
            f.gives
                .iter()
                .filter(|g| !g.mode.is_val())
                .map(|g| (g.mode, g.ty)),
        );
        slots
    }

    /// What a caller of the accessor `f` must know of its result: its parts,
    /// and how many facts the call and the release give.
    pub(super) fn accessor_gives(
        &self,
        st: &mut Store,
        f: &t::FnDecl,
        mut counts: GiveCounts,
    ) -> R<GiveCounts> {
        counts.parts = self.accessor_parts(st, f)?;
        if !counts.is_mixed() {
            return Ok(counts);
        }
        let b = Bindings::new(self.d, f);
        let (sig, _) = self.sig(st, f, &b.names, &b.contract, &mut restate::Sites::new())?;
        counts.results = sig.results;
        mark_released(st, &mut counts.parts, &sig);
        let count = |kind| counts.parts.iter().filter(|p| **p == kind).count();
        let (proofs, released) = (count(Part::Proof), count(Part::Release));
        counts.immediate += proofs;
        counts.release += released;
        Ok(counts)
    }

    /// The names of the parts of an accessor's result in its contract,
    /// where `result` names what the places hold.
    pub(super) fn accessor_part_terms(
        &self,
        f: &t::FnDecl,
        names: &[String],
        parts: &[Part],
        result: &str,
    ) -> Vec<(t::LocalId, c::TmTree)> {
        let value = k::value_name(result);
        let read = |p: c::Place| match p {
            c::Place::Loc { x } => c::TmTree::Var { x },
            c::Place::Field { p, f } => c::TmTree::Field {
                t: Arc::new(c::TmTree::Var {
                    x: root(&p).unwrap_or_default().to_string(),
                }),
                f,
            },
            _ => unreachable!("a part is a local or a field of one"),
        };
        let given: Vec<_> = f
            .gives
            .iter()
            .filter(|g| !g.mode.is_val())
            .map(|g| g.local)
            .collect();
        let written = parts.len() - given.len();
        let names_by_part = (0..written)
            .map(|i| {
                f.result_parts
                    .get(i)
                    .copied()
                    .or_else(|| (written == 1).then_some(f.result).flatten())
            })
            .chain(given.into_iter().map(Some));
        let terms = names_by_part.enumerate().filter_map(|(i, x)| {
            let x = x?;
            Some((
                x,
                match parts.get(i)? {
                    Part::Place => read(yielded_place(result, parts, i)),
                    Part::Owned => read(owned_place(&value, parts, i)),
                    Part::Logical => c::TmTree::Var {
                        x: names[x.0 as usize].clone(),
                    },
                    Part::Proof | Part::Release => return None,
                },
            ))
        });
        terms.collect()
    }
}

impl Body<'_> {
    /// The accessor call that `e` reads or borrows, if its result has
    /// several parts or begins with logical results.
    pub(super) fn call_apart<'e>(&self, e: &'e t::Expr) -> Option<&'e t::Expr> {
        let t::ExprKind::Call { callee, .. } = &e.kind else {
            return match &e.kind {
                t::ExprKind::Use { place, .. } | t::ExprKind::Borrow { place, .. } => {
                    self.call_apart(place)
                }
                _ => None,
            };
        };
        let path = self.tys.path(callee.item);
        if !self.tys.env.accessors.contains(path.as_str()) {
            return None;
        }
        let gives = self.tys.gives_count(&path);
        (gives.results > 0 || gives.is_mixed()).then_some(e)
    }

    /// The parts of the call `e` as its hold `x` binds them, the value the
    /// call returns beside the places, and the names of what it gives. The
    /// facts of the callee's own `gives` have fresh names.
    pub(super) fn held_parts(
        &mut self,
        e: &t::Expr,
        x: &str,
        gives: &GiveCounts,
    ) -> R<(Option<String>, Vec<String>)> {
        let named = mem::take(&mut self.hold_names);
        let leading = gives.results
            - (gives.parts.iter())
                .filter(|p| **p == Part::Logical)
                .count();
        let parts = whole_or(&gives.parts);
        let name = |fx: &mut Self, i: usize| match named.get(i).copied().flatten() {
            Some(local) => {
                fx.contract.push(local);
                fx.local(local)
            }
            None => fx.fresh("given"),
        };
        let mut results = vec![];
        let mut proofs = vec![];
        let mut held = vec![];
        for i in 0..leading {
            results.push(name(self, i));
            held.push(HeldPart::Given(results[i].clone()));
        }
        let owned: Vec<usize> = (0..parts.len())
            .filter(|&i| parts[i] == Part::Owned)
            .collect();
        let value = (!owned.is_empty()).then(|| self.fresh("t"));
        for (i, part) in parts.iter().enumerate() {
            held.push(match part {
                Part::Place => HeldPart::Place(yielded_place(x, &parts, i)),
                Part::Owned => {
                    let ty = c::Ty::unit();
                    let value = value.as_deref().unwrap_or_default();
                    HeldPart::Owned(owned_place(value, &parts, i), ty)
                }
                Part::Logical => {
                    results.push(name(self, leading + i));
                    HeldPart::Given(results[results.len() - 1].clone())
                }
                Part::Proof => {
                    proofs.push(name(self, leading + i));
                    HeldPart::Given(proofs[proofs.len() - 1].clone())
                }
                Part::Release => HeldPart::Release,
            });
        }
        self.fresh_results = results.clone();
        if let Some(value) = &value {
            let given = Self::borrowed_gives(e).map_or(0, |outputs| {
                outputs.iter().filter(|(_, g)| !g.mode.is_val()).count()
            });
            let written_len = held.len() - given;
            let written = match self.tys.d.ty(e.ty) {
                _ if given > 0 && written_len == 1 => vec![e.ty],
                t::Ty::Tuple(tys) if tys.len() == written_len => tys.clone(),
                _ => return unsupported(e.node, "a call's parts of another type"),
            };
            let mut tys = vec![];
            for i in owned {
                let ty = self.body_ty(e.node, written[leading + i])?;
                let ty = self.at_call_results(ty);
                if let HeldPart::Owned(_, at) = &mut held[leading + i] {
                    *at = ty.clone();
                }
                tys.push(ty);
            }
            let ty = if tys.len() == 1 {
                tys.remove(0)
            } else {
                c::Ty::tuple(tys)
            };
            self.owned.insert(value.clone(), ty);
        }
        self.parts_held.insert(x.to_string(), held);
        let own = gives.immediate - proofs.len();
        let mut binds = results;
        binds.extend((0..own).map(|_| self.fresh("given")));
        binds.extend(proofs);
        Ok((value, binds))
    }

    /// `let (a, b, ..) = f(..)`, perhaps after `&` or `&mut`, where the call
    /// is of an accessor whose result has parts that are no places
    /// (`fn.accessor.mixed`). An alias holds the call to the end of the
    /// block; otherwise each place is read and the access ends here.
    pub(super) fn bind_apart(&mut self, pat: &t::Pat, call: &t::Expr) -> R<()> {
        let depth = self.holds.len();
        let subs = match &pat.kind {
            t::PatKind::Tuple(subs) => &subs[..],
            t::PatKind::Wild => &[],
            _ => {
                return unsupported(
                    pat.node,
                    "a result with a place in it bound to this pattern",
                );
            }
        };
        self.hold_names = subs.iter().map(|p| name_of(p).flatten()).collect();
        let place = self.place(call)?;
        if self.ended() {
            return Ok(());
        }
        let c::Place::Loc { x: hold } = place else {
            return bug(call.node, "a call held by no name");
        };
        let held = self.parts_held.get(&hold).cloned().unwrap_or_default();
        let kept = binds_alias(pat);
        for (sub, part) in subs.iter().zip(&held) {
            match part {
                HeldPart::Owned(place, ty) => match name_of(sub) {
                    Some(Some(local)) => {
                        let x = self.local(local);
                        let o = self.take_part(sub.node, place.clone(), ty)?;
                        self.declare(x.clone(), ty.clone());
                        self.write_at(sub.node, c::Place::Loc { x }, c::RVal::Use { o });
                    }
                    Some(None) => {}
                    None => {
                        self.bind_pattern(sub, place.clone(), true, sub.ty, None, None)?;
                    }
                },
                HeldPart::Place(place) => {
                    if !matches!(sub.kind, t::PatKind::Wild) {
                        self.bind_pattern(sub, place.clone(), false, sub.ty, None, None)?;
                    }
                }
                HeldPart::Given(_) => match name_of(sub) {
                    Some(Some(local)) => self.check_proof_binding(local)?,
                    Some(None) => {}
                    None => {
                        return unsupported(
                            sub.node,
                            "a logical part of a call's result bound to a pattern",
                        );
                    }
                },
                HeldPart::Release => {}
            }
        }
        // the proofs given at the release, by the names that may use them
        let late: Vec<Option<t::LocalId>> = subs
            .iter()
            .zip(&held)
            .filter(|(_, part)| matches!(part, HeldPart::Release))
            .map(|(sub, _)| name_of(sub).flatten())
            .collect();
        if kept {
            let place = subs.iter().find_map(|p| match p.kind {
                t::PatKind::Bind { local, mode, .. } if mode != t::BindMode::ByValue => {
                    Some(self.locals[local.0 as usize].name.clone())
                }
                _ => None,
            });
            for local in late.into_iter().flatten() {
                self.unreleased
                    .insert(local, place.clone().unwrap_or_default());
            }
            return Ok(());
        }
        self.release_names.insert(hold, late.clone());
        self.release_down_to(depth);
        for local in late.into_iter().flatten() {
            self.check_proof_binding(local)?;
        }
        Ok(())
    }

    /// A call whose written result is followed by borrowed contract entries.
    pub(super) fn borrowed_gives(e: &t::Expr) -> Option<&[(usize, t::Give)]> {
        let t::ExprKind::Call { callee, .. } = &e.kind else {
            return None;
        };
        callee
            .outputs
            .iter()
            .any(|(_, g)| !g.mode.is_val())
            .then_some(&callee.outputs)
    }

    /// Whether the call's entire written result is an owned value.
    pub(super) fn owned_contract_result(&self, e: &t::Expr) -> bool {
        let Some(outputs) = Self::borrowed_gives(e) else {
            return false;
        };
        let t::ExprKind::Call { callee, .. } = &e.kind else {
            unreachable!("borrowed entries belong to a call");
        };
        let borrowed = outputs.iter().filter(|(_, g)| !g.mode.is_val()).count();
        let gives = self.tys.gives_count(&self.tys.path(callee.item));
        gives.results == 0
            && matches!(gives.parts.as_slice(), [Part::Owned, places @ ..] if places.len() == borrowed)
    }

    pub(super) fn hold_borrowed_gives(&mut self, e: &t::Expr) -> R<(String, Vec<HeldPart>)> {
        let t::ExprKind::Call {
            callee,
            args,
            needs,
        } = &e.kind
        else {
            return bug(e.node, "a hold of something other than a call");
        };
        let c::Place::Loc { x } = self.hold_call(e, callee, args, needs)? else {
            return bug(e.node, "a call held by no name");
        };
        let held = self.parts_held.get(&x).cloned().unwrap_or_default();
        Ok((x, held))
    }

    /// The place that the call `e`, held as `held`, is: its written result
    /// where that is one place, without the entries of its `gives`.
    pub(super) fn written_place(&self, e: &t::Expr, held: c::Place) -> c::Place {
        let Some(outputs) = Self::borrowed_gives(e) else {
            return held;
        };
        let given = outputs.iter().filter(|(_, g)| !g.mode.is_val()).count();
        let c::Place::Loc { x } = &held else {
            return held;
        };
        match self.parts_held.get(x).map(Vec::as_slice) {
            Some([HeldPart::Place(p), rest @ ..]) if rest.len() == given => p.clone(),
            _ => held,
        }
    }

    /// Take the written result of a held call, leaving the contract entries
    /// to the caller's choice of access extent.
    pub(super) fn read_contract_result(
        &mut self,
        e: &t::Expr,
        held: &[HeldPart],
        outputs: &[(usize, t::Give)],
    ) -> R<c::Operand> {
        let written = held.len() - outputs.iter().filter(|(_, g)| !g.mode.is_val()).count();
        if written != 1 {
            return unsupported(e.node, "a multipart written result read as one value");
        }
        match &held[0] {
            HeldPart::Owned(place, ty) => self.take_part(e.node, place.clone(), ty),
            HeldPart::Place(p) => {
                let ty = self.ty(e)?;
                if self.copy(&ty) {
                    Ok(c::Operand::Copy { p: p.clone() })
                } else {
                    Err(moved_from_yielded(e.node, self.tys.d.file))
                }
            }
            _ => unsupported(e.node, "a logical result read as a value"),
        }
    }

    pub(super) fn bind_borrowed_gives(
        &mut self,
        pat: &t::Pat,
        e: &t::Expr,
        mode: t::Mode,
    ) -> R<()> {
        let outputs = Self::borrowed_gives(e).expect("a call with borrowed entries");
        let (hold, held) = self.hold_borrowed_gives(e)?;
        let count = outputs.iter().filter(|(_, g)| !g.mode.is_val()).count();
        let (written, given) = held.split_at(held.len() - count);
        let depth = self.holds.len();
        match written {
            [HeldPart::Owned(p, ty)] => match name_of(pat) {
                Some(Some(local)) => {
                    let x = self.local(local);
                    let o = self.take_part(pat.node, p.clone(), ty)?;
                    self.declare(x.clone(), ty.clone());
                    self.write_at(pat.node, c::Place::Loc { x }, c::RVal::Use { o });
                }
                Some(None) => {}
                None => self.bind_pattern(pat, p.clone(), true, pat.ty, None, None)?,
            },
            [HeldPart::Place(p)] => {
                if !matches!(pat.kind, t::PatKind::Wild) {
                    self.bind_pattern(pat, p.clone(), false, pat.ty, None, None)?;
                }
            }
            _ => return unsupported(e.node, "a borrowed contract beside this written result"),
        }
        for ((_, g), part) in outputs.iter().filter(|(_, g)| !g.mode.is_val()).zip(given) {
            let HeldPart::Place(p) = part else {
                return bug(e.node, "a borrowed contract entry held as a value");
            };
            let h = self.hold_path(g.local, p.clone(), mode == t::Mode::Mut)?;
            self.holds.extend(h);
        }
        debug_assert!(self.holds.len() > depth);
        debug_assert!(self.holds.contains(&hold));
        Ok(())
    }

    /// An accessor with an owned written result can pass on the call's
    /// loans when its borrowed contract outputs match in order.
    fn forwards_borrowed_gives(&self, e: &t::Expr) -> bool {
        if self.giving.is_some()
            || !self.owned_contract_result(e)
            || !matches!(self.parts.as_slice(), [Part::Owned, ..])
        {
            return false;
        }
        let mut given = Self::borrowed_gives(e)
            .into_iter()
            .flatten()
            .map(|(_, g)| g)
            .filter(|g| !g.mode.is_val());
        let mut borrowed = self.gives.iter().filter(|g| !g.mode.is_val());
        // Every place in our result must come from a contract entry.
        if borrowed.clone().count() + 1 != self.parts.len() {
            return false;
        }
        borrowed.all(|want| {
            given.next().is_some_and(|have| {
                (have.mode == want.mode || have.mode == t::Mode::Mut && want.mode == t::Mode::Shr)
                    && self.tys.same_ty(have.ty, want.ty)
            })
        }) && given.next().is_none()
    }

    pub(super) fn yield_borrowed_gives(&mut self, e: &t::Expr) -> R<()> {
        if self.forwards_borrowed_gives(e) {
            return self.yield_apart(e);
        }
        let entries = self.giving.clone().unwrap_or_default();
        let borrowed: Vec<_> = self
            .gives
            .iter()
            .enumerate()
            .filter(|(_, g)| !g.mode.is_val())
            .map(|(i, g)| (entries.get(i), g.mode, g.ty))
            .collect();
        let written = self.parts.len() + self.leading_results - borrowed.len();
        let values = if written == 1 {
            std::slice::from_ref(e)
        } else if let t::ExprKind::Tuple(parts) = &e.kind {
            parts.as_slice()
        } else {
            return unsupported(
                e.node,
                "a borrowed contract beside a multipart result that is not a tuple",
            );
        };
        self.yield_written_parts(e.node, values, &borrowed)
    }

    /// Release the calls held since `depth`, innermost first.
    pub(super) fn release_down_to(&mut self, depth: usize) {
        while self.holds.len() > depth {
            let h = self.holds.pop().expect("a hold above the depth");
            self.release_hold(h);
        }
    }

    /// The part `field` of the held call `x`, if its parts are not all
    /// places.
    pub(super) fn held_part(&self, x: &str, field: &str) -> Option<&HeldPart> {
        self.parts_held.get(x)?.get(field.parse::<usize>().ok()?)
    }

    /// Yield `e` as this accessor's result with several parts: a tuple of
    /// them, or a call whose result has the same ones.
    pub(super) fn yield_apart(&mut self, e: &t::Expr) -> R<()> {
        let leading = self.leading_results;
        let parts = whole_or(&self.parts);
        if let Some(call) = self.call_apart(e) {
            let held = if Self::borrowed_gives(call).is_some() {
                self.hold_borrowed_gives(call)?.1
            } else {
                let place = self.place(call)?;
                if self.ended() {
                    return Ok(());
                }
                let c::Place::Loc { x } = place else {
                    return bug(e.node, "a call held by no name");
                };
                self.parts_held.get(&x).cloned().unwrap_or_default()
            };
            if held.len() != leading + parts.len() {
                return unsupported(e.node, "a call returned with other parts");
            }
            let mut ps = vec![];
            let mut values = vec![];
            let mut results = vec![];
            let mut proofs = vec![];
            for (i, part) in held.into_iter().enumerate() {
                match part {
                    HeldPart::Place(p) => ps.push(p),
                    HeldPart::Owned(p, ty) => values.push((self.take_part(e.node, p, &ty)?, ty)),
                    HeldPart::Given(x) => {
                        let t = self.id(&c::TmTree::Var { x });
                        let given = c::LArg::Term { t };
                        if i >= leading && parts[i - leading] == Part::Proof {
                            proofs.push(given);
                        } else {
                            results.push(given);
                        }
                    }
                    HeldPart::Release => proofs.push(self.proof_hole()),
                }
            }
            return self.yield_with(e.node, ps, values, results, proofs);
        }
        let t::ExprKind::Tuple(written) = &e.kind else {
            return unsupported(e.node, "a result with a place in it that is not a tuple");
        };
        self.yield_written_parts(e.node, written, &[])
    }

    fn yield_written_parts(
        &mut self,
        node: t::NodeId,
        written: &[t::Expr],
        borrowed: &[(Option<&t::Entry>, t::Mode, t::TyId)],
    ) -> R<()> {
        let leading = self.leading_results;
        let parts = whole_or(&self.parts);
        if written.len() + borrowed.len() != leading + parts.len() {
            return unsupported(node, "a result with other parts than declared");
        }
        let mut ps = vec![];
        let mut values = vec![];
        let mut results = vec![];
        let mut proofs = vec![];
        for p in &written[..leading] {
            results.push(self.given_part(p)?);
        }
        let written = &written[leading..];
        for (i, p) in written.iter().enumerate() {
            match parts[i] {
                Part::Place => ps.push(self.place(p)?),
                Part::Owned => {
                    let later =
                        !borrowed.is_empty() || written[i + 1..].iter().any(t::Expr::may_emit);
                    let o = self.operand_before(p, later)?;
                    if self.ended() {
                        return Ok(());
                    }
                    values.push((o, self.ty(p)?));
                }
                Part::Logical => results.push(self.given_part(p)?),
                Part::Proof | Part::Release => {}
            }
            if self.ended() {
                return Ok(());
            }
        }
        let mut used = Reserved::default();
        for &(entry, mode, ty) in borrowed {
            let (at, p) = if let Some(t::Entry::Passed(place)) = entry {
                (place.node, self.place(place)?)
            } else {
                let candidates = self.eligible_entries(node, ty, mode, &used)?;
                let candidates = candidates
                    .into_iter()
                    .filter(|h| {
                        let p = self.entry_place(h.local);
                        root(&p).is_none_or(|x| !self.owned.contains_key(x))
                    })
                    .collect();
                let Some(held) = self.choose_entry(candidates) else {
                    return Err(self.tys.missing_entry(node, ty, mode));
                };
                let p = self.held_place(&held);
                used.entries.push((held, mode));
                (node, p)
            };
            if self.ended() {
                return Ok(());
            }
            let roots = self.reached_through(root(&p).map(str::to_string));
            if roots.iter().any(|x| self.owned.contains_key(x)) {
                return Err(local_accessor_result(at, self.tys.d.file));
            }
            ps.push(p);
        }
        // The proofs may be about the places after them.
        for (p, part) in written.iter().zip(&parts) {
            match part {
                Part::Proof => proofs.push(c::LArg::Term {
                    t: self.logic_id(p)?,
                }),
                Part::Release => proofs.push(c::LArg::Term {
                    t: self.release_proof(p)?,
                }),
                _ => {}
            }
        }
        self.yield_with(node, ps, values, results, proofs)
    }

    fn given_part(&mut self, e: &t::Expr) -> R<c::LArg> {
        Ok(c::LArg::Term {
            t: self.logic_part(e)?,
        })
    }

    fn proof_hole(&mut self) -> c::LArg {
        let id = self.next_id;
        self.next_id += 1;
        c::LArg::Term {
            t: self.id(&c::TmTree::Hole { id }),
        }
    }

    /// `return places (ps; o; ..)`, with the owned values as one operand in
    /// a temporary that no drop on the way out ends.
    fn yield_with(
        &mut self,
        node: t::NodeId,
        ps: Vec<c::Place>,
        mut values: Vec<(c::Operand, c::Ty)>,
        results: Vec<c::LArg>,
        proofs: Vec<c::LArg>,
    ) -> R<()> {
        self.result_terms = results;
        let value = match values.len() {
            0 => None,
            1 => values.pop().map(|(o, ty)| (c::RVal::Use { o }, ty)),
            _ => {
                let (elems, tys) = values.into_iter().unzip();
                let elems = c::RVal::Tuple {
                    elems,
                    ty: None,
                    logical: vec![],
                };
                Some((elems, c::Ty::tuple(tys)))
            }
        };
        let value = value.map(|(r, ty)| {
            let x = self.temp(ty.clone());
            let p = c::Place::Loc { x: x.clone() };
            self.write_at(node, p.clone(), r);
            self.seg.flow.scope.retain(|y| *y != x);
            if self.copy(&ty) {
                c::Operand::Copy { p }
            } else {
                self.seg.flow.whole.remove(&x);
                c::Operand::Move { p }
            }
        });
        self.yield_places(ps, value, proofs)
    }
}
