//! Optional control-flow proof plan over the exact pre-cleanup body. It grants
//! no source visibility: the frontend separately checks lexical scopes and
//! merges. Erasing points must recover the ordinary core-derived obligation.
use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub enum Phase {
    Before,
    After,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct Boundary {
    pub path: Vec<usize>,
    pub phase: Phase,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Origin {
    Entry(usize),
    JoinChoice {
        site: u32,
        name: String,
        arm: bool,
    },
    JoinValue {
        site: u32,
        name: String,
    },
    JoinFact {
        site: u32,
        ordinal: usize,
    },
    CallFinal(String),
    CallResult(String),
    EntryRequirement,
    CallGuarantee,
    ResourceProof(String),
    ResourceValue(String),
    ResourceSnapshotRange,
    ComparisonResult(String),
    ComparisonFacts,
    BranchGuard(bool),
    EnumPayload {
        variant: String,
        name: Option<String>,
        ty: Ty,
    },
    EnumGuard(String),
    LoopInvariant(String),
    LoopValue(String),
    LoopPremise(String),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub path: Vec<usize>,
    pub origin: Origin,
    pub domain: Term,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointState {
    pub binders: Vec<Binder>,
    pub domains: Vec<Term>,
    pub locals: BTreeMap<String, plan::Capture>,
    pub local_order: Vec<String>,
    pub models: BTreeMap<String, Term>,
    pub evidence: Vec<(crate::TraitApplication, Term)>,
    pub entry_inputs: Vec<(String, Term)>,
}
#[derive(Clone, Debug)]
pub enum Step {
    Point(Boundary, PointState),
    Intro(Binder),
    ResourceRequirement(String, Term),
    Split(Vec<Step>, Vec<Step>),
    Goal(Term),
}
pub struct Plan {
    pub entry_domains: Vec<Term>,
    pub steps: Vec<Step>,
    pub condition_type: Term,
    pub goal: Term,
}
fn erase(steps: &[Step]) -> Result<Term> {
    let mut goal = None;
    for step in steps.iter().rev() {
        match (step, goal.take()) {
            (Step::Point(..), body) => goal = body,
            (Step::Intro(binder), Some(body)) => goal = Some(pi(binder.domain.clone(), body)),
            (Step::ResourceRequirement(_, required), Some(body)) => {
                goal = Some(conjunction(required.clone(), body));
            }
            (Step::Goal(body), None) => goal = Some(body.clone()),
            (Step::Split(yes, no), None) => {
                goal = Some(app(app(c("And"), erase(yes)?), erase(no)?))
            }
            _ => return Err("control proof plan has malformed terminal structure".into()),
        }
    }
    goal.ok_or_else(|| "control proof plan has no terminal obligation".into())
}
impl Plan {
    pub fn erased(&self) -> Result<Term> {
        Ok(self
            .entry_domains
            .iter()
            .rev()
            .fold(erase(&self.steps)?, |body, domain| pi(domain.clone(), body)))
    }
}

#[derive(Clone)]
enum Work {
    Statement(Vec<usize>),
    Boundary(Boundary),
}
pub(super) struct View<'a> {
    pub locals: &'a Locals,
    pub models: &'a Models,
    pub evidence: &'a Evidence,
    pub inputs: &'a [Term],
    pub names: &'a [String],
    pub readable: &'a HashSet<String>,
    pub unavailable: &'a HashMap<String, usize>,
}

#[derive(Clone)]
pub(super) struct Trace {
    requested: BTreeSet<Boundary>,
    visited: BTreeSet<Boundary>,
    work: VecDeque<Work>,
    current: Vec<usize>,
    domains: Vec<Term>,
    binders: Vec<Binder>,
    local_order: Vec<String>,
    pub steps: Vec<Step>,
}
impl Trace {
    pub fn new(body: &Stmt, points: &[Boundary], names: Vec<String>) -> Self {
        let work = if let Stmt::Block(code) = body {
            std::iter::once(Work::Boundary(Boundary {
                path: vec![],
                phase: Phase::Before,
            }))
            .chain((0..code.len()).map(|i| Work::Statement(vec![i])))
            .chain(std::iter::once(Work::Boundary(Boundary {
                path: vec![],
                phase: Phase::After,
            })))
            .collect()
        } else {
            VecDeque::from([Work::Statement(vec![])])
        };
        Self {
            requested: points.iter().cloned().collect(),
            visited: BTreeSet::new(),
            work,
            current: vec![],
            domains: vec![],
            binders: vec![],
            local_order: names,
            steps: vec![],
        }
    }
    pub fn start(&mut self, domains: &[Term]) {
        self.domains = domains.to_vec();
        self.binders = domains
            .iter()
            .enumerate()
            .map(|(i, d)| Binder {
                path: vec![],
                origin: Origin::Entry(i),
                domain: d.clone(),
            })
            .collect();
    }
    fn record(&mut self, boundary: Boundary, view: &View<'_>) {
        self.local_order
            .retain(|name| view.locals.contains_key(name));
        let mut added = view
            .locals
            .keys()
            .filter(|name| !self.local_order.contains(name))
            .cloned()
            .collect::<Vec<_>>();
        added.sort();
        for name in added {
            self.local_order.insert(0, name);
        }

        if !self.requested.contains(&boundary) {
            return;
        }
        self.visited.insert(boundary.clone());
        let state = PointState {
            binders: self.binders.clone(),
            local_order: self.local_order.clone(),
            domains: self.domains.clone(),
            locals: view
                .locals
                .iter()
                .map(|(name, local)| {
                    (
                        name.clone(),
                        plan::Capture {
                            ty: local.ty.clone(),
                            value: local.value.clone(),
                            readable: view.readable.contains(name),
                            exclusive_parent: local.origin.exclusive_parent(),
                            unavailable_at: view.unavailable.get(name).copied(),
                        },
                    )
                })
                .collect(),
            models: view
                .models
                .iter()
                .map(|(n, t)| (n.clone(), t.clone()))
                .collect(),
            evidence: view.evidence.clone(),
            entry_inputs: view
                .names
                .iter()
                .cloned()
                .zip(view.inputs.iter().cloned())
                .collect(),
        };
        self.steps.push(Step::Point(boundary, state));
    }
    pub fn point(&mut self, view: View<'_>) -> Result<()> {
        loop {
            match self.work.pop_front() {
                Some(Work::Boundary(boundary)) => self.record(boundary, &view),
                Some(Work::Statement(path)) => {
                    self.current = path.clone();
                    self.record(
                        Boundary {
                            path: path.clone(),
                            phase: Phase::Before,
                        },
                        &view,
                    );
                    self.work.push_front(Work::Boundary(Boundary {
                        path,
                        phase: Phase::After,
                    }));
                    return Ok(());
                }
                None => return Err("control proof plan lost the current statement address".into()),
            }
        }
    }
    pub fn block(&mut self, count: usize) {
        for index in (0..count).rev() {
            let mut path = self.current.clone();
            path.push(index);
            self.work.push_front(Work::Statement(path));
        }
    }
    pub fn intro(&mut self, domain: Term, origin: Origin) {
        self.domains.push(domain.clone());
        let binder = Binder {
            path: self.current.clone(),
            origin,
            domain,
        };
        self.binders.push(binder.clone());
        self.steps.push(Step::Intro(binder));
    }
    pub fn goal(&mut self, goal: Term) {
        self.steps.push(Step::Goal(goal));
    }
    pub fn fork(&self, arm: usize) -> Self {
        let mut work = self.work.clone();
        let mut path = self.current.clone();
        path.push(arm);
        work.push_front(Work::Statement(path));
        Self {
            requested: self.requested.clone(),
            visited: BTreeSet::new(),
            work,
            current: self.current.clone(),
            domains: self.domains.clone(),
            binders: self.binders.clone(),
            local_order: self.local_order.clone(),
            steps: vec![],
        }
    }
    pub fn split(&mut self, yes: Self, no: Self) {
        self.visited.extend(yes.visited);
        self.visited.extend(no.visited);
        self.steps.push(Step::Split(yes.steps, no.steps));
    }
    pub fn choices(&mut self, choices: Vec<Self>) {
        let mut steps = None;
        for choice in choices.into_iter().rev() {
            self.visited.extend(choice.visited);
            steps = Some(match steps {
                None => choice.steps,
                Some(rest) => vec![Step::Split(choice.steps, rest)],
            });
        }
        self.steps
            .extend(steps.unwrap_or_else(|| vec![Step::Goal(c("True"))]));
    }
}

/// Reconstruct runtime point contexts. The source policy layer must reject a
/// shared proof site until it has constructed a checked source join telescope.
pub fn derive(
    program: &crate::Program,
    function: &FnDecl,
    post: &TypedPostcondition,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
    points: &[Boundary],
) -> Result<Plan> {
    let mut trace = plan::Trace::for_control(function, points)?;
    let (condition_type, goal) = obligation_scoped(
        &program.fns,
        function,
        post,
        &program.generics.functions,
        Declarations {
            parameters,
            bounds,
            ..program.into()
        },
        Some(&mut trace),
    )?;
    let control = trace.control.take().ok_or("missing control proof trace")?;
    if control.requested != control.visited {
        return Err("control proof plan omitted a requested boundary".into());
    }
    let result = Plan {
        entry_domains: trace.entry_domains,
        steps: control.steps,
        condition_type,
        goal,
    };
    if result.erased()? != result.goal {
        return Err("control proof plan does not erase to the core-derived obligation".into());
    }
    Ok(result)
}

/// Source facts are distinct from the complete telescope needed by the kernel.
/// A lexical exit removes facts introduced there; control guards retain the
/// containing flow context and their original captured condition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FactOrigin {
    Runtime { path: Vec<usize>, origin: Origin },
    JoinValue(u32, String),
    Named(u32),
    NamedValue(u32),
    Anonymous(u32),
}
impl FactOrigin {
    pub fn binding(&self) -> Option<u32> {
        match self {
            Self::Named(id) | Self::NamedValue(id) => Some(*id),
            _ => None,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fact {
    pub origin: FactOrigin,
    pub owner: u32,
    pub ty: Term,
    pub proof: Term,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite {
    pub id: u32,
    pub owner: u32,
    pub model: Term,
    pub left: Term,
    pub right: Term,
    pub proof: Term,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceContext {
    pub scopes: Vec<u32>,
    pub facts: Vec<Fact>,
    pub rewrites: Vec<Rewrite>,
}
impl Default for SourceContext {
    fn default() -> Self {
        Self {
            scopes: vec![0],
            facts: vec![],
            rewrites: vec![],
        }
    }
}
#[derive(Clone, Debug)]
pub enum EventKind {
    Enter {
        parent: u32,
        scope: u32,
    },
    Leave(u32),
    Site(u32),
    Proved {
        id: u32,
        ty: Term,
        proof: Term,
    },
    BoundProof {
        id: u32,
        ty: Term,
        proof: Term,
    },
    BoundValue {
        id: u32,
        ty: Term,
        value: Term,
    },
    ExportProof {
        target: u32,
        id: u32,
        ty: Term,
        proof: Term,
    },
    Rewrite {
        id: u32,
        model: Term,
        left: Term,
        right: Term,
        proof: Term,
    },
}
#[derive(Clone, Debug)]
pub struct Event {
    pub boundary: Boundary,
    pub kind: EventKind,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourcePoint {
    pub id: u32,
    pub boundary: Boundary,
    pub state: PointState,
    pub source: SourceContext,
}
impl SourcePoint {
    /// Type-check a conditional proof using the binders reconstructed at this point.
    pub fn conditional_proof(
        &self,
        environment: &mut CheckedLogicEnv,
        written: Option<&Term>,
        expected: Option<&Term>,
        goal: &Term,
        continuation: Term,
    ) -> Result<Term> {
        conditional_proof(
            environment,
            &self.state.domains,
            written,
            expected,
            goal,
            continuation,
        )
    }
}

pub struct SourcePlan {
    pub kernel: Plan,
    pub points: Vec<SourcePoint>,
}

pub(super) fn check_at(
    environment: &mut CheckedLogicEnv,
    state: &PointState,
    value: Term,
    ty: Term,
) -> Result<()> {
    environment.check_in_context(&state.domains, &value, &ty)
}
/// Check the conditional proof P → goal in the telescope reconstructed for a
/// source site. The caller still needs authority to introduce P at that site.
/// This only constructs a lambda, even when the proposed premise is False.
pub fn conditional_proof(
    environment: &mut CheckedLogicEnv,
    domains: &[Term],
    written: Option<&Term>,
    expected: Option<&Term>,
    goal: &Term,
    continuation: Term,
) -> Result<Term> {
    let premise = written.or(expected).ok_or("missing expected proof type")?;
    let prop = Term::Sort { level: 0 };
    environment.check_in_context(domains, premise, &prop)?;
    if let (Some(_), Some(target)) = (written, expected) {
        environment.check_in_context(
            domains.iter().chain([premise]),
            &Term::Bound { index: 0 },
            &shift(target, 0)?,
        )?;
    }
    environment.check_in_context(domains, goal, &prop)?;
    let result = Term::Lam {
        domain: Box::new(premise.clone()),
        body: Box::new(continuation),
    };
    environment.check_in_context(domains, &result, &pi(premise.clone(), shift(goal, 0)?))?;
    Ok(result)
}

fn contains(term: &Term, needle: &Term) -> Result<bool> {
    if term == needle {
        return Ok(true);
    }
    Ok(match term {
        Term::App { r#fn, arg } => contains(r#fn, needle)? || contains(arg, needle)?,
        Term::Lam { domain, body } | Term::Pi { domain, body } => {
            contains(domain, needle)? || contains(body, &shift(needle, 0)?)?
        }
        Term::LetE {
            r#type,
            value,
            body,
        } => {
            contains(r#type, needle)?
                || contains(value, needle)?
                || contains(body, &shift(needle, 0)?)?
        }
        _ => false,
    })
}
impl SourceContext {
    fn owner(&self) -> u32 {
        *self.scopes.last().expect("permanent outer source scope")
    }
    fn control_facts(&self) -> Result<BTreeSet<usize>> {
        fn spine(term: &Term) -> (&Term, Vec<&Term>) {
            let mut head = term;
            let mut args = vec![];
            while let Term::App { r#fn, arg } = head {
                args.push(&**arg);
                head = r#fn;
            }
            args.reverse();
            (head, args)
        }
        fn guarded_value(term: &Term) -> Option<&Term> {
            let (Term::Constant { name, levels }, args) = spine(term) else {
                return None;
            };
            let [
                Term::Constant {
                    name: model,
                    levels: ml,
                },
                value,
                Term::Constant {
                    name: tag,
                    levels: tl,
                },
            ] = args.as_slice()
            else {
                return None;
            };
            (name == "Eq"
                && levels == &[1]
                && model == "Bool"
                && ml.is_empty()
                && tl.is_empty()
                && matches!(tag.as_str(), "Bool.true" | "Bool.false"))
            .then_some(*value)
        }
        fn comparison_value(term: &Term) -> Option<&Term> {
            let (Term::Constant { name, levels }, args) = spine(term) else {
                return None;
            };
            let [Term::Pi { domain, .. }, _] = args.as_slice() else {
                return None;
            };
            if name != "And" || !levels.is_empty() {
                return None;
            }
            guarded_value(domain)
        }
        fn joined_value(term: &Term) -> Option<&Term> {
            let (Term::Constant { name, levels }, args) = spine(term) else {
                return None;
            };
            let [_, value, _] = args.as_slice() else {
                return None;
            };
            (name == "Eq" && levels == &[1]).then_some(*value)
        }
        let mut selected = BTreeSet::new();
        let mut values = vec![];
        let mut dependencies = vec![];
        for (i, fact) in self.facts.iter().enumerate() {
            match &fact.origin {
                FactOrigin::Runtime {
                    origin: Origin::BranchGuard(_) | Origin::EnumGuard(_),
                    ..
                } => {
                    selected.insert(i);
                    if let Some(value) = guarded_value(&fact.ty) {
                        values.push(value);
                    }
                }
                FactOrigin::Runtime {
                    origin: Origin::ComparisonFacts,
                    ..
                } => {
                    if let Some(value) = comparison_value(&fact.ty) {
                        dependencies.push((i, value));
                    }
                }
                FactOrigin::JoinValue(..) => {
                    if let Some(value) = joined_value(&fact.ty) {
                        dependencies.push((i, value));
                    }
                }
                _ => {}
            }
        }
        // Reachability through actual comparison relations and checked generated
        // value equations. Never export unrelated user/callee facts, even when
        // their proposition happens to equal a required control relation.
        let mut at = 0;
        while at < values.len() {
            let needed = values[at];
            at += 1;
            for &(i, result) in &dependencies {
                if result != needed || !selected.insert(i) {
                    continue;
                }
                for &(_, dependency) in &dependencies {
                    if !values.contains(&dependency) && contains(&self.facts[i].ty, dependency)? {
                        values.push(dependency);
                    }
                }
            }
        }
        Ok(selected)
    }
    pub fn intro(&mut self, binder: &Binder) -> Result<()> {
        for fact in &mut self.facts {
            fact.ty = shift(&fact.ty, 0)?;
            fact.proof = shift(&fact.proof, 0)?;
        }
        for rewrite in &mut self.rewrites {
            rewrite.model = shift(&rewrite.model, 0)?;
            rewrite.left = shift(&rewrite.left, 0)?;
            rewrite.right = shift(&rewrite.right, 0)?;
            rewrite.proof = shift(&rewrite.proof, 0)?;
        }
        let category = match binder.origin {
            Origin::EntryRequirement => Some("requirement"),
            Origin::CallGuarantee => Some("call"),
            Origin::ResourceProof(_) => Some("resource"),
            Origin::ResourceSnapshotRange => Some("resourceRange"),
            Origin::ComparisonFacts => Some("comparison"),
            Origin::BranchGuard(_) => Some("guard"),
            Origin::EnumGuard(_) => Some("enumGuard"),
            _ => None,
        };
        if category.is_some() {
            self.facts.push(Fact {
                origin: FactOrigin::Runtime {
                    path: binder.path.clone(),
                    origin: binder.origin.clone(),
                },
                owner: self.owner(),
                ty: shift(&binder.domain, 0)?,
                proof: Term::Bound { index: 0 },
            });
        }
        Ok(())
    }
    pub fn event(
        &mut self,
        environment: &mut CheckedLogicEnv,
        state: &PointState,
        event: &EventKind,
    ) -> Result<()> {
        match event {
            EventKind::Enter { parent, scope } => {
                if *parent != self.owner() || *scope == 0 || self.scopes.contains(scope) {
                    return Err(
                        "source scopes must enter their current lexical parent exactly once".into(),
                    );
                }
                self.scopes.push(*scope);
            }
            EventKind::Leave(scope) => {
                if *scope == 0 || *scope != self.owner() {
                    return Err("source scopes must leave in lexical order".into());
                }
                self.scopes.pop();
                let parent = self.owner();
                let control = self.control_facts()?;
                let mut index = 0;
                self.facts.retain_mut(|f| {
                    let keep = control.contains(&index);
                    index += 1;
                    if f.owner != *scope {
                        true
                    } else if keep {
                        f.owner = parent;
                        true
                    } else {
                        false
                    }
                });
                self.rewrites.retain(|r| r.owner != *scope);
            }
            EventKind::Site(_) => {}
            EventKind::Proved { id, ty, proof }
            | EventKind::BoundProof { id, ty, proof }
            | EventKind::BoundValue {
                id,
                ty,
                value: proof,
            } => {
                let (origin, level) = match event {
                    EventKind::Proved { .. } => (FactOrigin::Anonymous(*id), 0),
                    EventKind::BoundValue { .. } => (FactOrigin::NamedValue(*id), 1),
                    _ => (FactOrigin::Named(*id), 0),
                };
                if self.facts.iter().any(|f| {
                    f.origin == origin
                        || origin
                            .binding()
                            .is_some_and(|id| f.origin.binding() == Some(id))
                }) {
                    return Err("a source fact was introduced twice".into());
                }
                check_at(environment, state, proof.clone(), ty.clone())?;
                check_at(environment, state, ty.clone(), Term::Sort { level })?;
                self.facts.push(Fact {
                    origin,
                    owner: self.owner(),
                    ty: ty.clone(),
                    proof: proof.clone(),
                });
            }
            EventKind::ExportProof {
                target,
                id,
                ty,
                proof,
            } => {
                if *target == self.owner() || !self.scopes.contains(target) {
                    return Err("an explicit export needs an active outer scope".into());
                }
                if self
                    .facts
                    .iter()
                    .any(|f| f.owner == *target && f.origin.binding() == Some(*id))
                {
                    return Err("kept proof assignments require a checked template and are not represented here".into());
                }
                check_at(environment, state, proof.clone(), ty.clone())?;
                check_at(environment, state, ty.clone(), Term::Sort { level: 0 })?;
                self.facts.push(Fact {
                    origin: FactOrigin::Named(*id),
                    owner: *target,
                    ty: ty.clone(),
                    proof: proof.clone(),
                });
            }
            EventKind::Rewrite {
                id,
                model,
                left,
                right,
                proof,
            } => {
                if self.rewrites.iter().any(|r| r.id == *id) || contains(right, left)? {
                    return Err(
                        "a rewrite is duplicated or contains its source in its replacement".into(),
                    );
                }
                let equation = [model.clone(), left.clone(), right.clone()]
                    .into_iter()
                    .fold(
                        Term::Constant {
                            name: "Eq".into(),
                            levels: vec![1],
                        },
                        app,
                    );
                check_at(environment, state, proof.clone(), equation)?;
                self.rewrites.push(Rewrite {
                    id: *id,
                    owner: self.owner(),
                    model: model.clone(),
                    left: left.clone(),
                    right: right.clone(),
                    proof: proof.clone(),
                });
            }
        }
        Ok(())
    }
}

/// Validate the finite source event map independently of any source proof
/// search. Until a checked merge is supplied, one source site has one path.
pub fn with_events(
    mut environment: CheckedLogicEnv,
    plan: Plan,
    events: &[Event],
) -> Result<SourcePlan> {
    with_events_mode(&mut environment, plan, events, false)
}
pub(super) fn with_events_mode(
    environment: &mut CheckedLogicEnv,
    plan: Plan,
    events: &[Event],
    allow_join: bool,
) -> Result<SourcePlan> {
    fn boundaries(steps: &[Step], counts: &mut BTreeMap<Boundary, usize>) {
        for step in steps {
            match step {
                Step::Point(at, _) => *counts.entry(at.clone()).or_default() += 1,
                Step::Split(a, b) => {
                    boundaries(a, counts);
                    boundaries(b, counts);
                }
                _ => {}
            }
        }
    }
    let mut counts = BTreeMap::new();
    boundaries(&plan.steps, &mut counts);
    let mut ids = BTreeSet::new();
    for event in events {
        if counts
            .get(&event.boundary)
            .is_none_or(|n| *n == 0 || (!allow_join && *n != 1))
        {
            return Err(
                "a source event is unreachable or requires a checked continuing join".into(),
            );
        }
        if let EventKind::Site(id) = event.kind
            && !ids.insert(id)
        {
            return Err("a source proof site was mapped more than once".into());
        }
    }
    fn collect(
        environment: &mut CheckedLogicEnv,
        steps: &[Step],
        events: &[Event],
        mut view: SourceContext,
        points: &mut Vec<SourcePoint>,
    ) -> Result<()> {
        for step in steps {
            match step {
                Step::Intro(binder) => view.intro(binder)?,
                Step::Point(at, state) => {
                    for event in events.iter().filter(|e| &e.boundary == at) {
                        view.event(environment, state, &event.kind)?;
                        if let EventKind::Site(id) = event.kind {
                            points.push(SourcePoint {
                                id,
                                boundary: at.clone(),
                                state: state.clone(),
                                source: view.clone(),
                            });
                        }
                    }
                }
                Step::Split(a, b) => {
                    collect(environment, a, events, view.clone(), points)?;
                    collect(environment, b, events, view.clone(), points)?;
                }
                Step::Goal(_) | Step::ResourceRequirement(..) => {}
            }
        }
        Ok(())
    }
    let mut points = vec![];
    collect(
        environment,
        &plan.steps,
        events,
        SourceContext::default(),
        &mut points,
    )?;
    points.sort_by_key(|p| p.id);
    Ok(SourcePlan {
        kernel: plan,
        points,
    })
}
