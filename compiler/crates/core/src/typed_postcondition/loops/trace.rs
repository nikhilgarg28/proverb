//! Read-only source boundaries over the actual loop obligation. These records
//! grant no facts. Source scopes and shared exits must be checked separately.
use super::*;
use crate::typed_postcondition::control::{Binder, Boundary, Origin, Phase, PointState};
use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

type Path = Vec<usize>;
#[derive(Clone, Debug)]
pub struct Point {
    pub boundary: Boundary,
    pub state: PointState,
    pub goal: Term,
}
#[derive(Clone, Debug)]
pub struct Cutpoint {
    pub path: Path,
    pub label: String,
    pub state: PointState,
    pub carried: Vec<(String, Ty)>,
    pub invariant_type: Term,
    /// Both goals are under the additional invariant binder.
    pub entry_goal: Term,
    pub head_goal: Term,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JumpKind {
    Break,
    Continue,
}
#[derive(Clone, Debug)]
pub struct Jump {
    pub path: Path,
    pub target_path: Path,
    pub label: String,
    pub kind: JumpKind,
    pub values: Vec<Term>,
    pub state: PointState,
    pub goal: Term,
}
/// A certificate recipe follows the same actual control traversal as the flat
/// trace. It grants no additional premises; erasure must recover the ordinary
/// obligation. Points share their state with the comparison report.
#[derive(Clone, Debug)]
pub enum Step {
    Point(Arc<Point>),
    Intro(Binder),
    Split(VecDeque<Step>, VecDeque<Step>),
    Loop {
        cutpoint: Box<Cutpoint>,
        head_binders: Vec<Binder>,
        body: VecDeque<Step>,
    },
    Jump {
        jump: Box<Jump>,
        continuation: Option<VecDeque<Step>>,
    },
    Goal(Term),
}
pub fn erase(steps: &VecDeque<Step>) -> Result<Term> {
    let mut result = None;
    for step in steps.iter().rev() {
        result = Some(match (step, result.take()) {
            (Step::Point(_), Some(goal)) => goal,
            (Step::Intro(b), Some(goal)) => pi(b.domain.clone(), goal),
            (Step::Goal(goal), None) => goal.clone(),
            (Step::Split(a, b), None) => conjunction(erase(a)?, erase(b)?),
            (
                Step::Loop {
                    cutpoint,
                    head_binders,
                    body,
                },
                None,
            ) => {
                let domains = head_binders
                    .iter()
                    .map(|b| b.domain.clone())
                    .collect::<Vec<_>>();
                let head = closed(&domains, erase(body)?, false);
                if head != cutpoint.head_goal {
                    return Err("proof loop recipe: head differs from its actual cutpoint".into());
                }
                exists_invariant(
                    cutpoint.invariant_type.clone(),
                    conjunction(cutpoint.entry_goal.clone(), head),
                )?
            }
            (Step::Jump { jump, continuation }, None) => {
                match (jump.kind, continuation) {
                    (JumpKind::Continue, None) => {}
                    (JumpKind::Break, Some(body)) if erase(body)? == jump.goal => {}
                    _ => {
                        return Err(
                            "proof loop recipe: jump changed its actual continuation".into()
                        );
                    }
                }
                jump.goal.clone()
            }
            _ => return Err("proof loop recipe: malformed terminal structure".into()),
        });
    }
    result.ok_or_else(|| "proof loop recipe: missing terminal obligation".into())
}
#[derive(Debug)]
pub struct Report {
    pub goal: Term,
    pub points: VecDeque<Arc<Point>>,
    pub loops: VecDeque<Cutpoint>,
    pub jumps: VecDeque<Jump>,
    pub steps: VecDeque<Step>,
}
impl Report {
    fn terminal(goal: Term) -> Self {
        Self {
            goal: goal.clone(),
            points: VecDeque::new(),
            loops: VecDeque::new(),
            jumps: VecDeque::new(),
            steps: VecDeque::from([Step::Goal(goal)]),
        }
    }
    fn point(
        mut self,
        requested: Option<&BTreeSet<Boundary>>,
        boundary: Boundary,
        state: PointState,
    ) -> Self {
        if requested.is_none_or(|r| r.contains(&boundary)) {
            let point = Arc::new(Point {
                boundary,
                state,
                goal: self.goal.clone(),
            });
            self.points.push_front(point.clone());
            self.steps.push_front(Step::Point(point));
        }
        self
    }
    fn introduce(mut self, binders: &[Binder]) -> Self {
        let domains = binders.iter().map(|b| b.domain.clone()).collect::<Vec<_>>();
        self.goal = closed(&domains, self.goal, false);
        for binder in binders.iter().rev() {
            self.steps.push_front(Step::Intro(binder.clone()));
        }
        self
    }
    fn together(mut yes: Self, no: Self) -> Self {
        yes.goal = conjunction(yes.goal, no.goal);
        yes.steps = VecDeque::from([Step::Split(yes.steps, no.steps)]);
        yes.points.extend(no.points);
        yes.loops.extend(no.loops);
        yes.jumps.extend(no.jumps);
        yes
    }
}
#[derive(Clone)]
enum Work<'a> {
    Statement(Path, &'a Stmt),
    After(Path),
}
#[derive(Clone)]
struct Frame<'a> {
    path: Path,
    label: String,
    names: Vec<String>,
    carried: Vec<(String, Ty)>,
    invariant: Term,
    continuation: Vec<Work<'a>>,
}
fn shift_frames<'a>(frames: &[Frame<'a>], n: usize) -> Result<Vec<Frame<'a>>> {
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
fn child(path: &[usize], index: usize) -> Path {
    path.iter().copied().chain([index]).collect()
}
struct Engine<'a> {
    requested: Option<&'a BTreeSet<Boundary>>,
    result_type: &'a Ty,
    input_names: Vec<String>,
}
impl Engine<'_> {
    fn point(
        &self,
        d: &Derivation<'_>,
        state: &State,
        inputs: &[Term],
        binders: &[Binder],
    ) -> PointState {
        PointState {
            binders: binders.to_vec(),
            domains: binders.iter().map(|b| b.domain.clone()).collect(),
            locals: state
                .locals
                .iter()
                .map(|(name, local)| {
                    (
                        name.clone(),
                        plan::Capture {
                            ty: local.ty.clone(),
                            value: local.value.clone(),
                            readable: local.value.is_some(),
                            unavailable_at: None,
                        },
                    )
                })
                .collect::<BTreeMap<_, _>>(),
            local_order: state.order.clone(),
            models: d.models.clone().into_iter().collect(),
            evidence: d.evidence.clone(),
            entry_inputs: self
                .input_names
                .iter()
                .cloned()
                .zip(inputs.iter().cloned())
                .collect(),
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn analyze<'a>(
        &self,
        d: &Derivation<'_>,
        mut state: State,
        inputs: Vec<Term>,
        frames: &[Frame<'a>],
        binders: &[Binder],
        work: &[Work<'a>],
    ) -> Result<Report> {
        let mut pending = work.iter().cloned().collect::<VecDeque<_>>();
        let mut prefixes = vec![];
        let result = loop {
            let first = pending
                .pop_front()
                .ok_or("proof loop trace: a path must return or jump")?;
            let rest = pending.make_contiguous();
            let (path, code) = match &first {
                Work::After(path) => {
                    let point = self.point(d, &state, &inputs, binders);
                    prefixes.push((
                        Boundary {
                            path: path.clone(),
                            phase: Phase::After,
                        },
                        point,
                    ));
                    continue;
                }
                Work::Statement(path, code) => (path, *code),
            };
            let before = self.point(d, &state, &inputs, binders);
            let continuation = |mut extra: Vec<Work<'a>>| {
                extra.push(Work::After(path.clone()));
                extra.extend_from_slice(rest);
                extra
            };
            let after = continuation(vec![]);
            let shifted_inputs = |n| {
                inputs
                    .iter()
                    .map(|v| shifts(v, n))
                    .collect::<Result<Vec<_>>>()
            };
            prefixes.push((
                Boundary {
                    path: path.clone(),
                    phase: Phase::Before,
                },
                before.clone(),
            ));
            let result = match code {
                Stmt::Block(code) => {
                    pending = continuation(
                        code.iter()
                            .enumerate()
                            .map(|(i, code)| Work::Statement(child(path, i), code))
                            .collect(),
                    )
                    .into();
                    continue;
                }
                Stmt::Skip => {
                    pending = after.into();
                    continue;
                }
                Stmt::Var(name, ty) => {
                    d.declarations.model(&d.models, ty)?;
                    if state
                        .locals
                        .insert(
                            name.clone(),
                            Local {
                                ty: ty.clone(),
                                value: None,
                            },
                        )
                        .is_some()
                    {
                        return Err("proof loop trace: duplicate local".into());
                    }
                    state.order.push(name.clone());
                    {
                        pending = after.into();
                        continue;
                    }
                }
                Stmt::Assign(Place::Loc(name), crate::RVal::Use(o)) => {
                    let ty = if *o == Operand::Unit {
                        Ty::Unit
                    } else {
                        d.operand_type(&state.locals, o)?
                    };
                    if state.locals.get(name).is_none_or(|l| l.ty != ty) {
                        return Err("proof loop trace: assignment type mismatch".into());
                    }
                    let value = state.consume(d, o)?;
                    state.locals.get_mut(name).unwrap().value = Some(value);
                    {
                        pending = after.into();
                        continue;
                    }
                }
                Stmt::Assign(Place::Loc(name), crate::RVal::Struct(ty, fields)) => {
                    state.construct(d, name, &Ty::Named(ty.clone()), fields)?;
                    pending = after.into();
                    continue;
                }
                Stmt::Assign(Place::Loc(name), crate::RVal::Construct(ty, fields)) => {
                    state.construct(d, name, ty, fields)?;
                    pending = after.into();
                    continue;
                }
                Stmt::Assign(Place::Loc(name), crate::RVal::Enum(ty, tag, arguments)) => {
                    state.variant(d, name, &Ty::Named(ty.clone()), tag, arguments)?;
                    pending = after.into();
                    continue;
                }
                Stmt::Assign(Place::Loc(name), crate::RVal::Variant(ty, tag, arguments)) => {
                    state.variant(d, name, ty, tag, arguments)?;
                    pending = after.into();
                    continue;
                }
                Stmt::Assign(Place::Loc(name), crate::RVal::Prim(op, left, right)) => {
                    if state.locals.get(name).is_none_or(|l| l.ty != Ty::Bool) {
                        return Err("proof loop trace: comparison destination is not Bool".into());
                    }
                    let ty = d.operand_type(&state.locals, left)?;
                    if ty != d.operand_type(&state.locals, right)? {
                        return Err("proof loop trace: comparison operand types differ".into());
                    }
                    let left = state.consume(d, left)?;
                    let right = state.consume(d, right)?;
                    let fact = comparison_facts(
                        op,
                        &ty,
                        shift(&left, 0)?,
                        shift(&right, 0)?,
                        Term::Bound { index: 0 },
                    )?;
                    let mut next = state.shifted(1)?;
                    next.locals.get_mut(name).unwrap().value = Some(Term::Bound { index: 0 });
                    let mut bs = binders.to_vec();
                    bs.push(Binder {
                        path: path.clone(),
                        origin: Origin::ComparisonResult(name.clone()),
                        domain: c("Bool"),
                    });
                    bs.push(Binder {
                        path: path.clone(),
                        origin: Origin::ComparisonFacts,
                        domain: fact.clone(),
                    });
                    self.analyze(
                        &shift_derivation(d, 2)?,
                        next.shifted(1)?,
                        shifted_inputs(2)?,
                        &shift_frames(frames, 2)?,
                        &bs,
                        &after,
                    )?
                    .introduce(&bs[binders.len()..])
                }
                Stmt::Assign(Place::Loc(name), call) => {
                    let (callee, args) = d.callee(call)?;
                    contract_shape(&callee)?;
                    if args.len() != callee.params.len()
                        || state.locals.get(name).is_none_or(|l| l.ty != callee.ret)
                    {
                        return Err("proof loop trace: call signature mismatch".into());
                    }
                    let mut values = vec![];
                    for (arg, parameter) in args.iter().zip(&callee.params) {
                        let operand = match (arg, parameter.mode) {
                            (crate::Arg::Val(o), Mode::Val) => o.clone(),
                            (crate::Arg::Shr(Place::Loc(name)), Mode::Shr) => {
                                Operand::Copy(Place::Loc(name.clone()))
                            }
                            _ => {
                                return Err("proof loop trace: call mode is not represented".into());
                            }
                        };
                        let ty = if operand == Operand::Unit {
                            Ty::Unit
                        } else {
                            d.operand_type(&state.locals, &operand)?
                        };
                        if ty != parameter.ty {
                            return Err("proof loop trace: call argument type mismatch".into());
                        }
                        values.push(state.consume(d, &operand)?);
                    }
                    let domain = d.declarations.model(&d.models, &callee.ret)?;
                    let mut next = state.shifted(1)?;
                    next.locals.get_mut(name).unwrap().value = Some(Term::Bound { index: 0 });
                    let mut domains = vec![domain.clone()];
                    let mut bs = binders.to_vec();
                    bs.push(Binder {
                        path: path.clone(),
                        origin: Origin::CallResult(name.clone()),
                        domain,
                    });
                    if let Some(post) = &callee.typed_postcondition {
                        let predicate =
                            d.declarations
                                .apply(&d.models, &d.evidence, post, &post.condition)?;
                        let fact = applied(
                            shift(&predicate, 0)?,
                            values
                                .iter()
                                .map(|v| shift(v, 0))
                                .collect::<Result<Vec<_>>>()?
                                .into_iter()
                                .chain([Term::Bound { index: 0 }]),
                        );
                        domains.push(fact.clone());
                        bs.push(Binder {
                            path: path.clone(),
                            origin: Origin::CallGuarantee,
                            domain: fact,
                        });
                        next = next.shifted(1)?;
                    }
                    let n = domains.len();
                    let continuation = self
                        .analyze(
                            &shift_derivation(d, n)?,
                            next,
                            shifted_inputs(n)?,
                            &shift_frames(frames, n)?,
                            &bs,
                            &after,
                        )?
                        .introduce(&bs[binders.len()..]);
                    let required = match &callee.typed_postcondition {
                        Some(post) => {
                            d.declarations
                                .requirement(&d.models, &d.evidence, post, &values)?
                        }
                        None => None,
                    };
                    match required {
                        Some(premise) => Report::together(Report::terminal(premise), continuation),
                        None => continuation,
                    }
                }
                Stmt::Drop(Place::Loc(name)) => {
                    state
                        .locals
                        .get_mut(name)
                        .ok_or("proof loop trace: unknown disposed place")?
                        .value = None;
                    {
                        pending = after.into();
                        continue;
                    }
                }
                Stmt::End(name) => {
                    state.locals.remove(name);
                    state.order.retain(|n| n != name);
                    {
                        pending = after.into();
                        continue;
                    }
                }
                Stmt::Ret(o, permissions) if permissions.is_empty() => {
                    let ty = if *o == Operand::Unit {
                        Ty::Unit
                    } else {
                        d.operand_type(&state.locals, o)?
                    };
                    if &ty != self.result_type {
                        return Err("proof loop trace: return type mismatch".into());
                    }
                    Report::terminal(app(
                        applied(d.post.clone(), inputs),
                        d.value(&state.locals, o)?,
                    ))
                }
                Stmt::Ite(test, yes, no) => self.branch(
                    d,
                    state,
                    inputs,
                    frames,
                    binders,
                    path,
                    test,
                    [(0, yes), (1, no)],
                    &after,
                )?,
                Stmt::CaseE(test, arms) => {
                    if d.operand_type(&state.locals, test)? != Ty::Bool {
                        self.enum_match(
                            d, state, inputs, frames, binders, path, test, arms, &after,
                        )?
                    } else {
                        if arms.len() != 2 || arms.iter().any(|a| !a.binds.is_empty()) {
                            return Err(
                                "proof loop trace: only Boolean cases are represented".into()
                            );
                        }
                        let (yes, a) = arms
                            .iter()
                            .enumerate()
                            .find(|(_, a)| a.variant == "true")
                            .ok_or("proof loop trace: missing true arm")?;
                        let (no, b) = arms
                            .iter()
                            .enumerate()
                            .find(|(_, a)| a.variant == "false")
                            .ok_or("proof loop trace: missing false arm")?;
                        self.branch(
                            d,
                            state,
                            inputs,
                            frames,
                            binders,
                            path,
                            test,
                            [(yes, &a.body), (no, &b.body)],
                            &after,
                        )?
                    }
                }
                Stmt::Cont(label) | Stmt::Brk(label) => {
                    let index = frames
                        .iter()
                        .position(|frame| &frame.label == label)
                        .ok_or("proof loop trace: jump has no enclosing target")?;
                    let frame = &frames[index];
                    let values = state.values(&frame.carried)?;
                    let kind = if matches!(code, Stmt::Cont(_)) {
                        JumpKind::Continue
                    } else {
                        JumpKind::Break
                    };
                    let mut report = if kind == JumpKind::Continue {
                        Report::terminal(applied(frame.invariant.clone(), values.clone()))
                    } else {
                        state.locals.retain(|name, _| frame.names.contains(name));
                        state.order = frame.names.clone();
                        self.analyze(
                            d,
                            state,
                            inputs,
                            &frames[index + 1..],
                            binders,
                            &frame.continuation,
                        )?
                    };
                    let jump = Jump {
                        path: path.clone(),
                        target_path: frame.path.clone(),
                        label: label.clone(),
                        kind,
                        values,
                        state: before.clone(),
                        goal: report.goal.clone(),
                    };
                    let continuation =
                        (kind == JumpKind::Break).then(|| std::mem::take(&mut report.steps));
                    report.steps = VecDeque::from([Step::Jump {
                        jump: Box::new(jump.clone()),
                        continuation,
                    }]);
                    report.jumps.push_front(jump);
                    report
                }
                Stmt::Loop(label, body) => {
                    if frames.iter().any(|f| &f.label == label) {
                        return Err("proof loop trace: duplicate active loop label".into());
                    }
                    let carried = carried_places(&state.types(), body)?;
                    let entry = state.values(&carried)?;
                    let mut models = d.models.clone();
                    let mut domains = vec![];
                    for (_, ty) in &carried {
                        domains.push(d.declarations.model(&models, ty)?);
                        models = shift_models(&models)?;
                    }
                    let invariant_type = closed(&domains, Term::Sort { level: 0 }, false);
                    let count = domains.len();
                    let head_values = (0..count)
                        .map(|i| Term::Bound {
                            index: (count - 1 - i) as u32,
                        })
                        .collect::<Vec<_>>();
                    let mut head = state.shifted(count + 1)?;
                    for ((name, _), value) in carried.iter().zip(&head_values) {
                        head.locals.get_mut(name).unwrap().value = Some(value.clone());
                    }
                    let invariant = Term::Bound {
                        index: count as u32,
                    };
                    let premise = applied(invariant.clone(), head_values);
                    let step_domains = domains
                        .iter()
                        .enumerate()
                        .map(|(i, t)| shift(t, i as u32))
                        .collect::<Result<Vec<_>>>()?;
                    let mut bs = binders.to_vec();
                    bs.push(Binder {
                        path: path.clone(),
                        origin: Origin::LoopInvariant(label.clone()),
                        domain: invariant_type.clone(),
                    });
                    bs.extend(
                        carried
                            .iter()
                            .zip(&step_domains)
                            .map(|((name, _), domain)| Binder {
                                path: path.clone(),
                                origin: Origin::LoopValue(name.clone()),
                                domain: domain.clone(),
                            }),
                    );
                    bs.push(Binder {
                        path: path.clone(),
                        origin: Origin::LoopPremise(label.clone()),
                        domain: premise.clone(),
                    });
                    let frame = Frame {
                        path: path.clone(),
                        label: label.clone(),
                        names: state.order,
                        carried: carried.clone(),
                        invariant,
                        continuation: after,
                    };
                    let mut inner = vec![frame];
                    inner.extend(shift_frames(frames, count + 1)?);
                    let mut report = self.analyze(
                        &shift_derivation(d, count + 2)?,
                        head.shifted(1)?,
                        shifted_inputs(count + 2)?,
                        &shift_frames(&inner, 1)?,
                        &bs,
                        &[Work::Statement(child(path, 0), body)],
                    )?;
                    let head_goal = closed(&step_domains, pi(premise, report.goal.clone()), false);
                    let entry_goal = applied(
                        Term::Bound { index: 0 },
                        entry
                            .iter()
                            .map(|t| shift(t, 0))
                            .collect::<Result<Vec<_>>>()?,
                    );
                    report.goal = exists_invariant(
                        invariant_type.clone(),
                        conjunction(entry_goal.clone(), head_goal.clone()),
                    )?;
                    let cutpoint = Cutpoint {
                        path: path.clone(),
                        label: label.clone(),
                        state: before.clone(),
                        carried,
                        invariant_type,
                        entry_goal,
                        head_goal,
                    };
                    report.steps = VecDeque::from([Step::Loop {
                        cutpoint: Box::new(cutpoint.clone()),
                        head_binders: bs[binders.len() + 1..].to_vec(),
                        body: report.steps,
                    }]);
                    report.loops.push_front(cutpoint);
                    report
                }
                _ => return Err("proof loop trace: runtime statement is not represented".into()),
            };
            break result;
        };
        Ok(prefixes
            .into_iter()
            .rev()
            .fold(result, |report, (boundary, point)| {
                report.point(self.requested, boundary, point)
            }))
    }
    #[allow(clippy::too_many_arguments)]
    fn enum_match<'a>(
        &self,
        d: &Derivation<'_>,
        mut state: State,
        inputs: Vec<Term>,
        frames: &[Frame<'a>],
        binders: &[Binder],
        path: &[usize],
        test: &Operand,
        arms: &'a [crate::Arm],
        rest: &[Work<'a>],
    ) -> Result<Report> {
        let program = d
            .declarations
            .program
            .ok_or("proof loop trace: missing enum declarations")?;
        let ty = d.operand_type(&state.locals, test)?;
        let value = state.consume(d, test)?;
        let branches = enum_branches::derive(program, &d.models, &ty, &value, arms)?;
        let mut reports = Vec::new();
        for branch in branches {
            let mut bs = binders.to_vec();
            for ((name, ty), domain) in branch
                .arm
                .binds
                .iter()
                .zip(&branch.types)
                .zip(&branch.domains)
            {
                bs.push(Binder {
                    path: path.to_vec(),
                    domain: domain.clone(),
                    origin: Origin::EnumPayload {
                        variant: branch.arm.variant.clone(),
                        name: name.clone(),
                        ty: ty.clone(),
                    },
                });
            }
            bs.push(Binder {
                path: path.to_vec(),
                domain: branch.equation.clone(),
                origin: Origin::EnumGuard(branch.arm.variant.clone()),
            });
            let count = bs.len() - binders.len();
            let work =
                std::iter::once(Work::Statement(child(path, branch.index), &branch.arm.body))
                    .chain(rest.iter().cloned())
                    .collect::<Vec<_>>();
            reports.push(
                self.analyze(
                    &shift_derivation(d, count)?,
                    state.enum_arm(&branch)?,
                    inputs
                        .iter()
                        .map(|i| shifts(i, count))
                        .collect::<Result<_>>()?,
                    &shift_frames(frames, count)?,
                    &bs,
                    &work,
                )?
                .introduce(&bs[binders.len()..]),
            );
        }
        Ok(reports
            .into_iter()
            .rev()
            .reduce(|rest, report| Report::together(report, rest))
            .unwrap_or_else(|| Report::terminal(c("True"))))
    }

    #[allow(clippy::too_many_arguments)]
    fn branch<'a>(
        &self,
        d: &Derivation<'_>,
        mut state: State,
        inputs: Vec<Term>,
        frames: &[Frame<'a>],
        binders: &[Binder],
        path: &[usize],
        test: &Operand,
        arms: [(usize, &'a Stmt); 2],
        rest: &[Work<'a>],
    ) -> Result<Report> {
        if d.operand_type(&state.locals, test)? != Ty::Bool {
            return Err("proof loop trace: branch condition is not Bool".into());
        }
        let condition = state.consume(d, test)?;
        let mut reports = vec![];
        for ((index, code), tag) in arms.into_iter().zip([true, false]) {
            let guard = equality(
                c("Bool"),
                condition.clone(),
                c(if tag { "Bool.true" } else { "Bool.false" }),
            );
            let mut bs = binders.to_vec();
            bs.push(Binder {
                path: path.to_vec(),
                origin: Origin::BranchGuard(tag),
                domain: guard.clone(),
            });
            let work = std::iter::once(Work::Statement(child(path, index), code))
                .chain(rest.iter().cloned())
                .collect::<Vec<_>>();
            reports.push(
                self.analyze(
                    &d.shifted()?,
                    state.shifted(1)?,
                    inputs.iter().map(|t| shift(t, 0)).collect::<Result<_>>()?,
                    &shift_frames(frames, 1)?,
                    &bs,
                    &work,
                )?
                .introduce(&bs[binders.len()..]),
            );
        }
        let no = reports.pop().unwrap();
        Ok(Report::together(reports.pop().unwrap(), no))
    }
}
#[derive(Debug)]
pub struct Plan {
    pub condition_type: Term,
    pub entry_domains: Vec<Term>,
    pub report: Report,
}
impl Plan {
    pub fn erased(&self) -> Result<Term> {
        Ok(closed(
            &self.entry_domains,
            erase(&self.report.steps)?,
            false,
        ))
    }
}
/// Each requested boundary must exist in actual control flow; duplicates reject.
/// Erasure is compared exactly with ordinary loop admission, independently of
/// any eventual source proof search, invariant choice or metadata consumer.
pub fn derive(
    program: &crate::Program,
    function: &FnDecl,
    post: &TypedPostcondition,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
    requested: Option<&[Boundary]>,
) -> Result<Plan> {
    let points = requested.map(|r| r.iter().cloned().collect::<BTreeSet<_>>());
    if requested
        .zip(points.as_ref())
        .is_some_and(|(a, b)| a.len() != b.len())
    {
        return Err("proof loop trace: duplicate requested boundary".into());
    }
    let declarations = Declarations {
        parameters,
        bounds,
        ..program.into()
    };
    let (scope, domains, _, models) = contract_scope(declarations, function, parameters, bounds)?;
    let code = function
        .body
        .as_ref()
        .ok_or("proof loop trace: missing function body")?;
    let mut evidence = scope.evidence.clone();
    for _ in &function.params {
        evidence = shift_evidence(&evidence)?;
    }
    let mut inputs = (0..function.params.len())
        .map(|i| Term::Bound {
            index: (function.params.len() - 1 - i) as u32,
        })
        .collect::<Vec<_>>();
    let mut locals = Locals::new();
    let names = function
        .params
        .iter()
        .map(|p| p.name.clone())
        .collect::<Vec<_>>();
    for (parameter, value) in function.params.iter().zip(&inputs) {
        if locals
            .insert(
                parameter.name.clone(),
                Local {
                    ty: parameter.ty.clone(),
                    value: Some(value.clone()),
                },
            )
            .is_some()
        {
            return Err("proof loop trace: duplicate parameter".into());
        }
    }
    if function.params.iter().any(|p| p.mode == Mode::Mut) {
        return Err("typed loop: mutable final models are not represented".into());
    }
    let mut d = Derivation {
        function_params: &function.params,
        functions: &program.fns,
        generic_functions: &program.generics.functions,
        post: declarations.apply(&models, &evidence, post, &post.condition)?,
        models,
        evidence,
        declarations,
    };
    let entry_domains = scope
        .domains
        .iter()
        .chain(&domains)
        .cloned()
        .collect::<Vec<_>>();
    let mut binders = entry_domains
        .iter()
        .enumerate()
        .map(|(i, domain)| Binder {
            path: vec![],
            origin: Origin::Entry(i),
            domain: domain.clone(),
        })
        .collect::<Vec<_>>();
    let required = declarations.requirement(&d.models, &d.evidence, post, &inputs)?;
    let mut state = State {
        locals,
        order: names.clone(),
    };
    if let Some(premise) = &required {
        binders.push(Binder {
            path: vec![],
            origin: Origin::EntryRequirement,
            domain: premise.clone(),
        });
        d = d.shifted()?;
        state = state.shifted(1)?;
        inputs = inputs.iter().map(|v| shift(v, 0)).collect::<Result<_>>()?;
    }
    let mut report = Engine {
        requested: points.as_ref(),
        result_type: &function.ret,
        input_names: names,
    }
    .analyze(
        &d,
        state,
        inputs,
        &[],
        &binders,
        &[Work::Statement(vec![], code)],
    )?;
    report = report.introduce(&binders[entry_domains.len()..]);
    report.goal = closed(&entry_domains, report.goal, false);
    let (condition_type, goal) = obligation_in(program, function, post, parameters, bounds)?;
    if report.goal != goal {
        return Err("proof loop trace: metadata erasure changed the ordinary obligation".into());
    }
    if let Some(points) = points {
        for boundary in points {
            if !report.points.iter().any(|p| p.boundary == boundary) {
                return Err("proof loop trace: requested boundary is unreachable or absent".into());
            }
        }
    }
    let plan = Plan {
        condition_type,
        entry_domains,
        report,
    };
    if plan.erased()? != plan.report.goal {
        return Err("proof loop recipe: erasure differs from the ordinary obligation".into());
    }
    Ok(plan)
}
