//! Loop obligations over actual whole-place effects. Invariants are ordinary
//! quantified logical witnesses: every entry/backedge and exit is checked.
//! This module grants no source visibility and assumes no callee body facts.
use super::*;
pub mod condition;
pub mod exit;
pub mod head;
pub mod shared_exit;
pub mod source;
pub mod trace;
use std::collections::{BTreeMap, BTreeSet};

pub fn contains_loop(code: &Stmt) -> bool {
    match code {
        Stmt::Loop(..) => true,
        Stmt::Block(xs) => xs.iter().any(contains_loop),
        Stmt::Ite(_, a, b) => contains_loop(a) || contains_loop(b),
        Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
            arms.iter().any(|arm| contains_loop(&arm.body))
        }
        _ => false,
    }
}
pub(super) fn shifts(t: &Term, n: usize) -> Result<Term> {
    (0..n).try_fold(t.clone(), |term, _| shift(&term, 0))
}
fn applied(t: Term, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(t, app)
}
fn closed(ds: &[Term], body: Term, lambda: bool) -> Term {
    ds.iter().rev().fold(body, |body, domain| {
        if lambda {
            Term::Lam {
                domain: Box::new(domain.clone()),
                body: Box::new(body),
            }
        } else {
            pi(domain.clone(), body)
        }
    })
}
fn check_at(env: &mut CheckedLogicEnv, ds: &[Term], term: Term, ty: Term) -> Result<()> {
    env.check_in_context(ds, &term, &ty)
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Exit {
    Next,
    Return,
    Break(String),
    Continue(String),
}
type Effects = BTreeMap<Exit, BTreeSet<String>>;
fn merge_effects(left: &mut Effects, right: Effects) {
    for (exit, writes) in right {
        left.entry(exit).or_default().extend(writes);
    }
}
fn consumed(operand: &Operand, writes: &mut BTreeSet<String>) -> Result<()> {
    match operand {
        Operand::Move(Place::Loc(name) | Place::Field(name, _)) => {
            writes.insert(name.clone());
        }
        Operand::Move(_) => return Err("typed loop: projected moves are not represented".into()),
        _ => {}
    }
    Ok(())
}
fn effects(code: &Stmt) -> Result<Effects> {
    let runtime_call = runtime_token_assignment(code);
    let code = runtime_call.as_ref().unwrap_or(code);
    let mut writes = BTreeSet::new();
    match code {
        Stmt::Skip | Stmt::Var(..) => {}
        Stmt::Assign(Place::Loc(name), value) => {
            writes.insert(name.clone());
            match value {
                crate::RVal::Use(o) => consumed(o, &mut writes)?,
                crate::RVal::Struct(_, fields) | crate::RVal::Construct(_, fields) => {
                    for (_, o) in fields {
                        consumed(o, &mut writes)?;
                    }
                }
                crate::RVal::Enum(_, _, arguments) | crate::RVal::Variant(_, _, arguments) => {
                    for argument in arguments {
                        consumed(argument, &mut writes)?;
                    }
                }
                crate::RVal::Prim(_, a, b) => {
                    consumed(a, &mut writes)?;
                    consumed(b, &mut writes)?;
                }
                crate::RVal::Call(_, args, _, _) | crate::RVal::Instance(_, args, _, _) => {
                    for arg in args {
                        match arg {
                            crate::Arg::Val(o) => consumed(o, &mut writes)?,
                            crate::Arg::Shr(_) => {}
                            crate::Arg::Mut(Place::Loc(name)) => {
                                writes.insert(name.clone());
                            }
                            crate::Arg::Mut(_) => {
                                return Err(
                                    "typed loop: projected mutable call effects are not represented".into()
                                );
                            }
                        }
                    }
                }
                _ => return Err("typed loop: value effects are not represented".into()),
            }
        }
        Stmt::Drop(Place::Loc(name)) | Stmt::End(name) | Stmt::Release(name) => {
            writes.insert(name.clone());
        }
        Stmt::EliminateFalse | Stmt::Ret(..) => {
            return Ok(BTreeMap::from([(Exit::Return, writes)]));
        }
        Stmt::TokenStep(step) if matches!(step.as_ref(), TokenStep::RuntimeReturn(..)) => {
            return Ok(BTreeMap::from([(Exit::Return, writes)]));
        }
        Stmt::TokenStep(_) => {}
        Stmt::Brk(label) => return Ok(BTreeMap::from([(Exit::Break(label.clone()), writes)])),
        Stmt::Cont(label) => return Ok(BTreeMap::from([(Exit::Continue(label.clone()), writes)])),
        Stmt::Block(code) => {
            let mut paths = BTreeMap::from([(Exit::Next, writes)]);
            for statement in code {
                let Some(prefix) = paths.remove(&Exit::Next) else {
                    break;
                };
                let mut next = effects(statement)?;
                for writes in next.values_mut() {
                    writes.extend(prefix.iter().cloned());
                }
                merge_effects(&mut paths, next);
            }
            return Ok(paths);
        }
        Stmt::Ite(test, yes, no) => {
            consumed(test, &mut writes)?;
            let mut paths = effects(yes)?;
            merge_effects(&mut paths, effects(no)?);
            for changed in paths.values_mut() {
                changed.extend(writes.iter().cloned());
            }
            return Ok(paths);
        }
        Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
            if let Stmt::CaseE(test, _) = code {
                consumed(test, &mut writes)?;
            }
            let mut paths = Effects::new();
            for arm in arms {
                let mut branch = effects(&arm.body)?;
                if let Stmt::CasePlace(crate::CaseAccess::MoveBound, place, _) = code
                    && !arm.binds.is_empty()
                {
                    let moved = Operand::Move(place.clone());
                    for changed in branch.values_mut() {
                        consumed(&moved, changed)?;
                    }
                }
                merge_effects(&mut paths, branch);
            }
            for changed in paths.values_mut() {
                changed.extend(writes.iter().cloned());
            }
            return Ok(paths);
        }
        Stmt::Loop(label, body) => {
            let mut inner = effects(body)?;
            let repeated = inner
                .remove(&Exit::Continue(label.clone()))
                .unwrap_or_default();
            inner.remove(&Exit::Next);
            let mut paths = Effects::new();
            for (exit, mut writes) in inner {
                writes.extend(repeated.iter().cloned());
                let exit = if exit == Exit::Break(label.clone()) {
                    Exit::Next
                } else {
                    exit
                };
                paths.entry(exit).or_default().extend(writes);
            }
            return Ok(paths);
        }
        _ => return Err("typed loop: statement effects are not represented".into()),
    }
    Ok(BTreeMap::from([(Exit::Next, writes)]))
}

/// Preserve declaration order. Read-only captures are not replaced by arbitrary
/// head values. Unsupported projected/mutable effects reject rather than vanish.
pub fn carried_places(types: &[(String, Ty)], body: &Stmt) -> Result<Vec<(String, Ty)>> {
    let changed = effects(body)?
        .into_iter()
        .filter(|(exit, _)| *exit != Exit::Return)
        .flat_map(|(_, writes)| writes)
        .collect::<BTreeSet<_>>();
    Ok(types
        .iter()
        .filter(|(name, _)| changed.contains(name))
        .cloned()
        .collect())
}
#[derive(Clone)]
struct State {
    locals: Locals,
    order: Vec<String>,
}
impl State {
    fn enum_arm(
        &self,
        d: &Derivation<'_>,
        subject: &enum_branches::Subject<'_>,
        branch: &enum_branches::Branch<'_>,
    ) -> Result<Self> {
        if branch
            .arm
            .binds
            .iter()
            .any(|name| self.locals.contains_key(name))
        {
            return Err("typed loop: payload binding shadows an existing place".into());
        }
        let count = branch.domains.len();
        let mut next = if let Some(moved) = subject.arm_move(branch.arm) {
            let mut state = self.clone();
            state.consume(d, &moved)?;
            state.shifted(count + 1)?
        } else {
            self.shifted(count + 1)?
        };
        for (index, (name, ty)) in branch.arm.binds.iter().zip(&branch.types).enumerate() {
            next.order.push(name.clone());
            next.locals.insert(
                name.clone(),
                Local {
                    origin: if matches!(
                        subject,
                        enum_branches::Subject::Place(crate::CaseAccess::ShareBound, _)
                    ) {
                        LocalOrigin::SharedHold
                    } else {
                        LocalOrigin::Binding
                    },
                    ty: ty.clone(),
                    value: Some(Term::Bound {
                        index: u32::try_from(count - index)
                            .map_err(|_| "typed loop: too many enum payloads")?,
                    }),
                },
            );
        }
        Ok(next)
    }
    fn shifted(&self, n: usize) -> Result<Self> {
        let locals = (0..n).try_fold(self.locals.clone(), |ls, _| shifted(&ls))?;
        Ok(Self {
            locals,
            order: self.order.clone(),
        })
    }
    fn call(
        &mut self,
        d: &Derivation<'_>,
        name: &str,
        call: &crate::RVal,
    ) -> Result<calls::Transition> {
        let ty = self
            .locals
            .get(name)
            .ok_or("typed loop: missing call destination")?
            .ty
            .clone();
        let transition = d.call_transition(name, &ty, call, |operand, expected| {
            let actual = if *operand == Operand::Unit {
                Ty::Unit
            } else {
                d.operand_type(&self.locals, operand)?
            };
            if &actual != expected {
                return Err("typed loop: call argument type mismatch".into());
            }
            self.consume(d, operand)
        })?;
        transition.update_places(&mut self.locals)?;
        Ok(transition)
    }
    fn consume(&mut self, d: &Derivation<'_>, operand: &Operand) -> Result<Term> {
        let term = d.value(&self.locals, operand)?;
        if let Operand::Move(Place::Loc(name) | Place::Field(name, _)) = operand {
            self.locals.get_mut(name).unwrap().value = None;
        }
        Ok(term)
    }
    fn construct(
        &mut self,
        d: &Derivation<'_>,
        name: &str,
        ty: &Ty,
        fields: &[(String, Operand)],
    ) -> Result<()> {
        if self.locals.get(name).is_none_or(|local| local.ty != *ty) {
            return Err("typed loop: constructor destination type mismatch".into());
        }
        let value = d.construct(&self.locals, ty, fields)?;
        for (_, operand) in fields {
            self.consume(d, operand)?;
        }
        self.locals.get_mut(name).unwrap().value = Some(value);
        Ok(())
    }
    fn variant(
        &mut self,
        d: &Derivation<'_>,
        name: &str,
        ty: &Ty,
        tag: &str,
        arguments: &[Operand],
    ) -> Result<()> {
        if self.locals.get(name).is_none_or(|local| local.ty != *ty) {
            return Err("typed loop: enum destination type mismatch".into());
        }
        let value = d.variant(&self.locals, ty, tag, arguments)?;
        for operand in arguments {
            self.consume(d, operand)?;
        }
        self.locals.get_mut(name).unwrap().value = Some(value);
        Ok(())
    }
    fn values(&self, carried: &[(String, Ty)]) -> Result<Vec<Term>> {
        carried
            .iter()
            .map(|(name, ty)| {
                let local = self
                    .locals
                    .get(name)
                    .ok_or("typed loop: carried place ended")?;
                if local.ty != *ty {
                    return Err("typed loop: carried place type changed".into());
                }
                local
                    .value
                    .clone()
                    .ok_or("typed loop: unavailable carried place is not represented".into())
            })
            .collect()
    }
    fn types(&self) -> Vec<(String, Ty)> {
        self.order
            .iter()
            .filter_map(|name| self.locals.get(name).map(|v| (name.clone(), v.ty.clone())))
            .collect()
    }
}
#[derive(Clone)]
struct Frame<'a> {
    label: String,
    names: Vec<String>,
    carried: Vec<(String, Ty)>,
    invariant: Term,
    rest: Vec<&'a Stmt>,
}
fn shifted_frames<'a>(frames: &[Frame<'a>], n: usize) -> Result<Vec<Frame<'a>>> {
    frames
        .iter()
        .map(|frame| {
            Ok(Frame {
                invariant: shifts(&frame.invariant, n)?,
                ..frame.clone()
            })
        })
        .collect()
}
/// `exists invariant, entry invariant ∧ step invariant`, Church-encoded with
/// ordinary Pi/application. The result proposition is fresh and cannot escape.
pub fn exists_invariant(ty: Term, property: Term) -> Result<Term> {
    Ok(pi(
        Term::Sort { level: 0 },
        pi(
            pi(
                shift(&ty, 0)?,
                pi(shift(&property, 1)?, Term::Bound { index: 2 }),
            ),
            Term::Bound { index: 1 },
        ),
    ))
}
pub(super) fn shift_derivation<'a>(d: &Derivation<'a>, n: usize) -> Result<Derivation<'a>> {
    let mut result = d.shifted()?;
    for _ in 1..n {
        result = result.shifted()?;
    }
    if n == 0 {
        return Err("typed loop: zero derivation shift".into());
    }
    Ok(result)
}
pub(super) fn body(
    d: &Derivation<'_>,
    f: &FnDecl,
    locals: Locals,
    inputs: Vec<Term>,
    code: &Stmt,
) -> Result<Term> {
    walk(
        d,
        &f.ret,
        State {
            locals,
            order: f.params.iter().map(|p| p.name.clone()).collect(),
        },
        inputs,
        &[],
        &[code],
    )
}
fn walk_call<'a>(
    d: &Derivation<'_>,
    result_ty: &Ty,
    mut state: State,
    inputs: Vec<Term>,
    frames: &[Frame<'a>],
    rest: &[&'a Stmt],
    (name, call): (&str, &crate::RVal),
) -> Result<Term> {
    let transition = state.call(d, name, call)?;
    let count = transition.binders.len();
    let inputs = inputs
        .iter()
        .map(|term| shifts(term, count))
        .collect::<Result<Vec<_>>>()?;
    let tail = walk(
        &shift_derivation(d, count)?,
        result_ty,
        state,
        inputs,
        &shifted_frames(frames, count)?,
        rest,
    )?;
    let goal = transition
        .binders
        .into_iter()
        .rev()
        .fold(tail, |g, (_, domain)| pi(domain, g));
    Ok(match transition.requirement {
        Some(premise) => conjunction(premise, goal),
        None => goal,
    })
}

fn walk<'a>(
    d: &Derivation<'_>,
    result_ty: &Ty,
    mut state: State,
    inputs: Vec<Term>,
    frames: &[Frame<'a>],
    code: &[&'a Stmt],
) -> Result<Term> {
    // Ordinary statements do not consume host stack. Only logical binders,
    // branches and loop certificates recursively build dependent goals.
    let mut pending = code
        .iter()
        .copied()
        .collect::<std::collections::VecDeque<_>>();
    loop {
        let statement = pending
            .pop_front()
            .ok_or("typed loop: a path must return or jump")?;
        let rest = pending.make_contiguous();
        let shift_inputs = |n| {
            inputs
                .iter()
                .map(|t| shifts(t, n))
                .collect::<Result<Vec<_>>>()
        };
        if let Some(o) = d.return_operand(statement) {
            let ty = if *o == Operand::Unit {
                Ty::Unit
            } else {
                d.operand_type(&state.locals, o)?
            };
            if &ty != result_ty {
                return Err("typed loop: return type mismatch".into());
            }
            return d.return_goal(&state.locals, &inputs, o);
        }
        match statement {
            Stmt::Block(statements) => {
                for statement in statements.iter().rev() {
                    pending.push_front(statement);
                }
                continue;
            }
            Stmt::Skip => {}
            Stmt::TokenStep(step) => {
                if let Some(runtime_call) = runtime_token_assignment(statement) {
                    let Stmt::Assign(Place::Loc(name), call) = runtime_call else {
                        return Err(
                            "typed loop: projected call destinations are not represented".into(),
                        );
                    };
                    return walk_call(d, result_ty, state, inputs, frames, rest, (&name, &call));
                }
                let transition = d.token_transition(&state.locals, step)?;
                if transition.unchanged() {
                    continue;
                }
                let next = transition.next.as_ref().unwrap_or(d);
                let goal = if let Some((_, domain)) = transition.binder {
                    let frames = shifted_frames(frames, 1)?;
                    pi(
                        domain,
                        walk(
                            next,
                            result_ty,
                            state.shifted(1)?,
                            shift_inputs(1)?,
                            &frames,
                            rest,
                        )?,
                    )
                } else {
                    walk(next, result_ty, state, inputs, frames, rest)?
                };
                return Ok(match transition.required {
                    Some((_, premise)) => conjunction(premise, goal),
                    None => goal,
                });
            }
            Stmt::Var(name, ty) => {
                d.declarations.model(&d.models, ty)?;
                if state.locals.contains_key(name) {
                    return Err("typed loop: duplicate local".into());
                }
                state.locals.insert(
                    name.clone(),
                    Local {
                        origin: LocalOrigin::Binding,
                        ty: ty.clone(),
                        value: None,
                    },
                );
                state.order.push(name.clone());
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Use(o)) => {
                let ty = if *o == Operand::Unit {
                    Ty::Unit
                } else {
                    d.operand_type(&state.locals, o)?
                };
                if state.locals.get(name).is_none_or(|local| local.ty != ty) {
                    return Err("typed loop: assignment changes place type".into());
                }
                let term = state.consume(d, o)?;
                state.locals.get_mut(name).unwrap().value = Some(term);
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Struct(ty, fields)) => {
                state.construct(d, name, &Ty::Named(ty.clone()), fields)?;
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Construct(ty, fields)) => {
                state.construct(d, name, ty, fields)?;
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Enum(ty, tag, arguments)) => {
                state.variant(d, name, &Ty::Named(ty.clone()), tag, arguments)?;
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Variant(ty, tag, arguments)) => {
                state.variant(d, name, ty, tag, arguments)?;
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Prim(op, a, b)) => {
                if state
                    .locals
                    .get(name)
                    .is_none_or(|local| local.ty != Ty::Bool)
                {
                    return Err("typed loop: comparison destination must be Bool".into());
                }
                let ty = d.operand_type(&state.locals, a)?;
                if ty != d.operand_type(&state.locals, b)? {
                    return Err("typed loop: comparison types differ".into());
                }
                let left = state.consume(d, a)?;
                let right = state.consume(d, b)?;
                let fact = comparison_facts(
                    op,
                    &ty,
                    shift(&left, 0)?,
                    shift(&right, 0)?,
                    Term::Bound { index: 0 },
                )?;
                let mut next = state.shifted(1)?;
                next.locals.get_mut(name).unwrap().value = Some(Term::Bound { index: 0 });
                let goal = walk(
                    &shift_derivation(d, 2)?,
                    result_ty,
                    next.shifted(1)?,
                    shift_inputs(2)?,
                    &shifted_frames(frames, 2)?,
                    rest,
                )?;
                return Ok(pi(c("Bool"), pi(fact, goal)));
            }
            Stmt::Assign(Place::Loc(name), call) => {
                return walk_call(d, result_ty, state, inputs, frames, rest, (name, call));
            }
            Stmt::Drop(Place::Loc(name)) => {
                state
                    .locals
                    .get_mut(name)
                    .ok_or("typed loop: unknown disposed place")?
                    .value = None;
            }
            Stmt::End(name) | Stmt::Release(name) => {
                if matches!(statement, Stmt::Release(_))
                    && !state
                        .locals
                        .get(name)
                        .is_some_and(|l| matches!(l.origin, LocalOrigin::SharedHold))
                {
                    return Err("typed release requires a selected shared payload".into());
                }
                state.locals.remove(name);
                state.order.retain(|n| n != name);
            }
            Stmt::EliminateFalse => return Ok(c("False")),
            Stmt::Ite(test, yes, no) => {
                return branch(d, result_ty, state, inputs, frames, test, [yes, no], rest);
            }
            Stmt::CasePlace(access, p, arms) => {
                return enum_match(
                    d,
                    result_ty,
                    state,
                    inputs,
                    frames,
                    enum_branches::Subject::Place(*access, p),
                    arms,
                    rest,
                );
            }
            Stmt::CaseE(test, arms) => {
                if d.operand_type(&state.locals, test)? != Ty::Bool {
                    return enum_match(
                        d,
                        result_ty,
                        state,
                        inputs,
                        frames,
                        enum_branches::Subject::Value(test),
                        arms,
                        rest,
                    );
                }
                if arms.len() != 2 || arms.iter().any(|arm| !arm.binds.is_empty()) {
                    return Err("typed loop: only Boolean cases are represented".into());
                }
                let yes = arms
                    .iter()
                    .find(|a| a.variant == "true")
                    .ok_or("typed loop: missing true arm")?;
                let no = arms
                    .iter()
                    .find(|a| a.variant == "false")
                    .ok_or("typed loop: missing false arm")?;
                return branch(
                    d,
                    result_ty,
                    state,
                    inputs,
                    frames,
                    test,
                    [&yes.body, &no.body],
                    rest,
                );
            }
            Stmt::Cont(label) | Stmt::Brk(label) => {
                let index = frames
                    .iter()
                    .position(|f| &f.label == label)
                    .ok_or("typed loop: jump has no enclosing target")?;
                let frame = &frames[index];
                let values = state.values(&frame.carried)?;
                if matches!(statement, Stmt::Cont(_)) {
                    return Ok(applied(frame.invariant.clone(), values));
                }
                state.locals.retain(|name, _| frame.names.contains(name));
                state.order = frame.names.clone();
                return walk(
                    d,
                    result_ty,
                    state,
                    inputs,
                    &frames[index + 1..],
                    &frame.rest,
                );
            }
            Stmt::Loop(label, inner) => {
                if frames.iter().any(|f| &f.label == label) {
                    return Err("typed loop: duplicate active label".into());
                }
                let carried = carried_places(&state.types(), inner)?;
                let entry = state.values(&carried)?;
                let mut models = d.models.clone();
                let mut domains = vec![];
                for (_, ty) in &carried {
                    domains.push(d.declarations.model(&models, ty)?);
                    models = shift_models(&models)?;
                }
                let invariant_ty = closed(&domains, Term::Sort { level: 0 }, false);
                let count = domains.len();
                let head_values = (0..count)
                    .map(|i| {
                        Ok(Term::Bound {
                            index: u32::try_from(count - 1 - i)
                                .map_err(|_| "typed loop: too many carried places")?,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                let mut head = state.shifted(count + 1)?;
                for ((name, _), term) in carried.iter().zip(&head_values) {
                    head.locals.get_mut(name).unwrap().value = Some(term.clone());
                }
                let invariant = Term::Bound {
                    index: u32::try_from(count)
                        .map_err(|_| "typed loop: too many carried places")?,
                };
                let premise = applied(invariant.clone(), head_values);
                let frame = Frame {
                    label: label.clone(),
                    names: state.order,
                    carried,
                    invariant,
                    rest: rest.to_vec(),
                };
                let mut inner_frames = vec![frame];
                inner_frames.extend(shifted_frames(frames, count + 1)?);
                let head_goal = walk(
                    &shift_derivation(d, count + 2)?,
                    result_ty,
                    head.shifted(1)?,
                    shift_inputs(count + 2)?,
                    &shifted_frames(&inner_frames, 1)?,
                    &[inner],
                )?;
                let step_domains = domains
                    .iter()
                    .enumerate()
                    .map(|(i, t)| shift(t, i as u32))
                    .collect::<Result<Vec<_>>>()?;
                let step = closed(&step_domains, pi(premise, head_goal), false);
                let entry = applied(
                    Term::Bound { index: 0 },
                    entry
                        .iter()
                        .map(|v| shift(v, 0))
                        .collect::<Result<Vec<_>>>()?,
                );
                return exists_invariant(invariant_ty, conjunction(entry, step));
            }
            _ => return Err("typed loop: runtime statement not represented".into()),
        }
    }
}
#[allow(clippy::too_many_arguments)]
fn branch<'a>(
    d: &Derivation<'_>,
    result_ty: &Ty,
    mut state: State,
    inputs: Vec<Term>,
    frames: &[Frame<'a>],
    test: &Operand,
    arms: [&'a Stmt; 2],
    rest: &[&'a Stmt],
) -> Result<Term> {
    if d.operand_type(&state.locals, test)? != Ty::Bool {
        return Err("typed loop: condition must be Bool".into());
    }
    let test = state.consume(d, test)?;
    let mut goals = vec![];
    for (arm, tag) in arms.into_iter().zip([true, false]) {
        let guard = equality(
            c("Bool"),
            test.clone(),
            c(if tag { "Bool.true" } else { "Bool.false" }),
        );
        let code = std::iter::once(arm)
            .chain(rest.iter().copied())
            .collect::<Vec<_>>();
        let goal = walk(
            &d.shifted()?,
            result_ty,
            state.shifted(1)?,
            inputs
                .iter()
                .map(|i| shift(i, 0))
                .collect::<Result<Vec<_>>>()?,
            &shifted_frames(frames, 1)?,
            &code,
        )?;
        goals.push(pi(guard, goal));
    }
    Ok(conjunction(goals.remove(0), goals.remove(0)))
}

#[allow(clippy::too_many_arguments)]
fn enum_match<'a>(
    d: &Derivation<'_>,
    result_ty: &Ty,
    mut state: State,
    inputs: Vec<Term>,
    frames: &[Frame<'a>],
    subject: enum_branches::Subject<'_>,
    arms: &'a [crate::Arm],
    rest: &[&'a Stmt],
) -> Result<Term> {
    let program = d
        .declarations
        .program
        .ok_or("typed loop: missing enum declarations")?;
    let test = subject.observation();
    let ty = d.operand_type(&state.locals, &test)?;
    let value = state.consume(d, &test)?;
    let branches = enum_branches::derive(program, &d.models, &ty, &value, arms, &subject, false)?;
    let mut goals = Vec::new();
    for branch in branches {
        let count = branch.domains.len() + 1;
        let code = std::iter::once(&branch.arm.body)
            .chain(rest.iter().copied())
            .collect::<Vec<_>>();
        let goal = walk(
            &shift_derivation(d, count)?,
            result_ty,
            state.enum_arm(d, &subject, &branch)?,
            inputs
                .iter()
                .map(|i| shifts(i, count))
                .collect::<Result<_>>()?,
            &shifted_frames(frames, count)?,
            &code,
        )?;
        goals.push(closed(&branch.domains, pi(branch.equation, goal), false));
    }
    Ok(goals
        .into_iter()
        .rev()
        .reduce(|rest, goal| conjunction(goal, rest))
        .unwrap_or_else(|| c("True")))
}

fn binder_map(term: &Term, depth: u32, f: &impl Fn(u32, u32) -> Result<Term>) -> Result<Term> {
    Ok(match term {
        Term::Bound { index } => f(*index, depth)?,
        Term::App { r#fn, arg } => app(binder_map(r#fn, depth, f)?, binder_map(arg, depth, f)?),
        Term::Lam { domain, body } => Term::Lam {
            domain: Box::new(binder_map(domain, depth, f)?),
            body: Box::new(binder_map(body, depth + 1, f)?),
        },
        Term::Pi { domain, body } => pi(
            binder_map(domain, depth, f)?,
            binder_map(body, depth + 1, f)?,
        ),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(binder_map(r#type, depth, f)?),
            value: Box::new(binder_map(value, depth, f)?),
            body: Box::new(binder_map(body, depth + 1, f)?),
        },
        _ => term.clone(),
    })
}
fn remove(term: &Term, index: u32) -> Result<Term> {
    binder_map(term, 0, &|i, depth| {
        if i == depth + index {
            return Err("typed loop: existential result escapes".into());
        }
        Ok(Term::Bound {
            index: if i > depth + index { i - 1 } else { i },
        })
    })
}
pub fn replace_invariant(term: &Term, index: u32, predicate: &Term) -> Result<Term> {
    binder_map(term, 0, &|i, depth| {
        if i == depth + index {
            shifts(predicate, depth as usize)
        } else {
            Ok(Term::Bound {
                index: if i > depth + index { i - 1 } else { i },
            })
        }
    })
}
fn and_parts(t: &Term) -> Option<(&Term, &Term)> {
    let Term::App {
        r#fn: first,
        arg: right,
    } = t
    else {
        return None;
    };
    let Term::App {
        r#fn: head,
        arg: left,
    } = &**first
    else {
        return None;
    };
    (**head == c("And")).then_some((left, right))
}
pub struct InvariantGoals {
    pub r#type: Term,
    pub entry: Term,
    pub body: Term,
}
/// Opens only the Church shape derived from the actual code. The owner chooses
/// no invariant axiom: the predicate and both specialized premises must check.
pub fn specialize(
    env: &mut CheckedLogicEnv,
    ds: &[Term],
    goal: &Term,
    predicate: &Term,
) -> Result<InvariantGoals> {
    let Term::Pi {
        domain: proposition,
        body: result,
    } = goal
    else {
        return Err("typed loop: expected invariant cutpoint".into());
    };
    let Term::Pi {
        domain: handler,
        body: final_result,
    } = &**result
    else {
        return Err("typed loop: expected invariant handler".into());
    };
    let Term::Pi {
        domain: ty,
        body: property,
    } = &**handler
    else {
        return Err("typed loop: expected invariant function".into());
    };
    let Term::Pi {
        domain: property,
        body: conclusion,
    } = &**property
    else {
        return Err("typed loop: expected invariant obligations".into());
    };
    if **proposition != (Term::Sort { level: 0 })
        || **final_result != (Term::Bound { index: 1 })
        || **conclusion != (Term::Bound { index: 2 })
    {
        return Err("typed loop: malformed existential cutpoint".into());
    }
    let ty = remove(ty, 0)?;
    let property = remove(property, 1)?;
    check_at(env, ds, goal.clone(), Term::Sort { level: 0 })?;
    check_at(env, ds, predicate.clone(), ty.clone())?;
    let specialized = replace_invariant(&property, 0, predicate)?;
    let (entry, body) =
        and_parts(&specialized).ok_or("typed loop: expected entry and body obligations")?;
    check_at(env, ds, entry.clone(), Term::Sort { level: 0 })?;
    check_at(env, ds, body.clone(), Term::Sort { level: 0 })?;
    Ok(InvariantGoals {
        r#type: ty,
        entry: entry.clone(),
        body: body.clone(),
    })
}
pub fn discharge(
    env: &mut CheckedLogicEnv,
    ds: &[Term],
    goal: &Term,
    predicate: &Term,
    entry: Term,
    body: Term,
) -> Result<Term> {
    let goals = specialize(env, ds, goal, predicate)?;
    check_at(env, ds, entry.clone(), goals.entry.clone())?;
    check_at(env, ds, body.clone(), goals.body.clone())?;
    let Term::Pi {
        domain: proposition,
        body: rest,
    } = goal
    else {
        unreachable!()
    };
    let Term::Pi {
        domain: handler, ..
    } = &**rest
    else {
        unreachable!()
    };
    let package = applied(
        c("And.intro"),
        [
            shifts(&goals.entry, 2)?,
            shifts(&goals.body, 2)?,
            shifts(&entry, 2)?,
            shifts(&body, 2)?,
        ],
    );
    let proof = closed(
        &[(**proposition).clone(), (**handler).clone()],
        applied(Term::Bound { index: 0 }, [shifts(predicate, 2)?, package]),
        true,
    );
    check_at(env, ds, proof.clone(), goal.clone())?;
    Ok(proof)
}

#[derive(Clone)]
pub struct KeptTemplate {
    pub id: u32,
    pub family: Term,
}
#[derive(Clone)]
pub struct KeptInvariant {
    pub r#type: Term,
    pub predicate: Term,
    pub templates: Vec<KeptTemplate>,
    pub domains: Vec<Term>,
}
fn conjunctions(facts: &[Term]) -> Term {
    facts
        .iter()
        .rev()
        .fold(c("True"), |tail, fact| conjunction(fact.clone(), tail))
}
impl KeptInvariant {
    /// Shift the complete family telescope, preserving dependencies on its
    /// earlier arguments. Shifting each extracted domain at depth zero would
    /// incorrectly retarget those argument binders.
    pub fn shifted(&self, amount: usize) -> Result<Self> {
        let ty = shifts(&self.r#type, amount)?;
        let mut domains = vec![];
        let mut end = &ty;
        while let Term::Pi { domain, body } = end {
            domains.push((**domain).clone());
            end = body;
        }
        if domains.len() != self.domains.len() || *end != (Term::Sort { level: 0 }) {
            return Err("typed loop: malformed kept family telescope".into());
        }
        Ok(Self {
            r#type: ty,
            predicate: shifts(&self.predicate, amount)?,
            templates: self
                .templates
                .iter()
                .map(|t| {
                    Ok(KeptTemplate {
                        id: t.id,
                        family: shifts(&t.family, amount)?,
                    })
                })
                .collect::<Result<_>>()?,
            domains,
        })
    }
    pub fn new(
        env: &mut CheckedLogicEnv,
        ds: &[Term],
        ty: Term,
        templates: Vec<KeptTemplate>,
    ) -> Result<Self> {
        let mut ids = BTreeSet::new();
        for t in &templates {
            if !ids.insert(t.id) {
                return Err("typed loop: duplicate kept binding".into());
            }
            check_at(env, ds, t.family.clone(), ty.clone())?;
        }
        let mut domains = vec![];
        let mut end = &ty;
        while let Term::Pi { domain, body } = end {
            domains.push((**domain).clone());
            end = body;
        }
        if *end != (Term::Sort { level: 0 }) {
            return Err("typed loop: a kept family must end in Prop".into());
        }
        let count = domains.len();
        let facts = templates
            .iter()
            .map(|t| {
                Ok(applied(
                    shifts(&t.family, count)?,
                    (0..count).map(|i| Term::Bound {
                        index: (count - 1 - i) as u32,
                    }),
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let predicate = closed(&domains, conjunctions(&facts), true);
        check_at(env, ds, predicate.clone(), ty.clone())?;
        Ok(Self {
            r#type: ty,
            predicate,
            templates,
            domains,
        })
    }
    pub fn establish(
        &self,
        env: &mut CheckedLogicEnv,
        ds: &[Term],
        values: &[Term],
        proofs: &[Term],
    ) -> Result<Term> {
        if values.len() != self.domains.len() || proofs.len() != self.templates.len() {
            return Err("typed loop: kept argument count mismatch".into());
        }
        let facts = self
            .templates
            .iter()
            .map(|t| applied(t.family.clone(), values.to_vec()))
            .collect::<Vec<_>>();
        for (fact, proof) in facts.iter().zip(proofs) {
            check_at(env, ds, proof.clone(), fact.clone())?;
        }
        let mut result = c("True.intro");
        for (i, proof) in proofs.iter().enumerate().rev() {
            result = applied(
                c("And.intro"),
                [
                    facts[i].clone(),
                    conjunctions(&facts[i + 1..]),
                    proof.clone(),
                    result,
                ],
            );
        }
        check_at(
            env,
            ds,
            result.clone(),
            applied(self.predicate.clone(), values.to_vec()),
        )?;
        Ok(result)
    }
    pub fn project(
        &self,
        env: &mut CheckedLogicEnv,
        ds: &[Term],
        values: &[Term],
        proof: Term,
    ) -> Result<Vec<(u32, Term, Term)>> {
        if values.len() != self.domains.len() {
            return Err("typed loop: kept head argument count mismatch".into());
        }
        check_at(
            env,
            ds,
            proof.clone(),
            applied(self.predicate.clone(), values.to_vec()),
        )?;
        let facts = self
            .templates
            .iter()
            .map(|t| applied(t.family.clone(), values.to_vec()))
            .collect::<Vec<_>>();
        let mut remaining = proof;
        let mut result = vec![];
        for (i, template) in self.templates.iter().enumerate() {
            let tail = conjunctions(&facts[i + 1..]);
            let selected = applied(
                c("And.left"),
                [facts[i].clone(), tail.clone(), remaining.clone()],
            );
            check_at(env, ds, selected.clone(), facts[i].clone())?;
            result.push((template.id, facts[i].clone(), selected));
            remaining = applied(c("And.right"), [facts[i].clone(), tail, remaining]);
        }
        Ok(result)
    }
}
