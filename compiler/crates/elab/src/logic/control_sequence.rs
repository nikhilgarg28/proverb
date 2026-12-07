//! Source proof search follows lexical control scopes, while its resulting
//! certificate retains every runtime binder and every erased checked term.
use super::*;
use crate::lower::{PatternNames, ProofEvent, ProofSites};
use proverb_core::typed_postcondition::control::{
    Boundary, EventKind, Fact, FactOrigin, Origin, Plan, PointState, SourceContext, SourcePoint,
};
use proverb_core::typed_postcondition::join;
use std::collections::BTreeMap;
mod exports;
mod loops;
mod steps;
use steps::{Step, Steps};

/// Lexical owner and the value/rewrite stack lengths saved on entry.
type SourceScopes = Vec<(u32, usize, usize)>;

#[derive(Clone)]
struct Saved {
    parameters: Vec<(u32, Term)>,
    values: Vec<(u32, Term, usize)>,
    rewrites: Vec<opening::Rewrite>,
    runtime: BTreeMap<u32, sequence::RuntimeValue>,
    visible: Option<(usize, Vec<Term>)>,
    conditions: Option<(usize, Vec<Term>)>,
    equations: Vec<opening::Rewrite>,
}
impl Saved {
    fn new(cx: &Context<'_>) -> Self {
        Self {
            parameters: cx.parameters.clone(),
            values: cx.local_values.clone(),
            rewrites: cx.rewrites.clone(),
            runtime: cx.runtime_values.clone(),
            visible: cx.visible_facts.clone(),
            conditions: cx.join_conditions.clone(),
            equations: cx.join_rewrites.clone(),
        }
    }
    fn restore(&self, cx: &mut Context<'_>) {
        cx.parameters = self.parameters.clone();
        cx.local_values = self.values.clone();
        cx.rewrites = self.rewrites.clone();
        cx.runtime_values = self.runtime.clone();
        cx.visible_facts = self.visible.clone();
        cx.join_conditions = self.conditions.clone();
        cx.join_rewrites = self.equations.clone();
    }
}
enum Recipe {
    Value(Term),
    Hole(usize),
    Intro(Term, Box<Recipe>),
    Check(Term, Term, Box<Recipe>),
    SharedCheck(usize, Box<Recipe>),
    Pair(Term, Term, Box<Recipe>, Box<Recipe>),
    Loop {
        hole: usize,
        goal: Term,
        head_domains: Vec<Term>,
        body: Box<Recipe>,
    },
}
impl Recipe {
    fn finish(self, holes: &[Option<(Term, Term)>]) -> Term {
        match self {
            Self::Value(t) => t,
            Self::Hole(i) => {
                holes[i]
                    .clone()
                    .expect("every shared source return was proved")
                    .1
            }
            Self::Intro(d, p) => lam(d, p.finish(holes)),
            Self::Check(t, v, p) => sequence::checked_let(t, v, p.finish(holes)),
            Self::SharedCheck(i, p) => {
                let (ty, value) = holes[i]
                    .clone()
                    .expect("every shared proof statement was checked");
                sequence::checked_let(ty, value, p.finish(holes))
            }
            Self::Pair(a, b, l, r) => {
                apps(c("And.intro"), [a, b, l.finish(holes), r.finish(holes)])
            }
            Self::Loop { .. } => unreachable!("loop recipes use checked invariant assembly"),
        }
    }
}
struct Certificate {
    goal: Term,
    proof: Recipe,
}
struct SharedSite<'a> {
    point: SourcePoint,
    saved: Saved,
    scopes: SourceScopes,
    event_index: usize,
    event: &'a ProofEvent,
    goal: Option<Term>,
    hole: usize,
}
struct Branch {
    id: u32,
    initial: join::FlowState,
    saved: Saved,
    scopes: SourceScopes,
    arms: Vec<join::FlowState>,
    started: bool,
}
struct Replay<'a, 's> {
    sites: &'a ProofSites,
    events: BTreeMap<Boundary, Vec<(usize, &'a ProofEvent)>>,
    gives: Node<'s>,
    block: Node<'s>,
    initial: usize,
    consumed: usize,
    first_fork: Option<usize>,
    shared: Vec<SharedSite<'a>>,
    loop_mode: bool,
    loop_owners: BTreeMap<u32, u32>,
    loop_entries: BTreeMap<usize, proverb_core::typed_postcondition::loops::trace::Cutpoint>,
    loop_jumps: BTreeMap<usize, proverb_core::typed_postcondition::loops::trace::Jump>,
}
fn spine(term: &Term) -> (&Term, Vec<Term>) {
    let mut head = term;
    let mut args = vec![];
    while let Term::App { r#fn, arg } = head {
        args.push((**arg).clone());
        head = r#fn;
    }
    args.reverse();
    (head, args)
}
fn equality(model: Term, left: Term, right: Term) -> Term {
    apps(cu("Eq", vec![1]), [model, left, right])
}
/// Boolean elimination uses only the shared source context and its checked
/// conditional equations. Neither arm receives runtime-private guarantees.
pub(super) fn proof_by_join_cases(
    cx: &mut Context<'_>,
    goal: &Term,
    conditions: &[Term],
) -> Option<Term> {
    if let Some(proof) = cx.proof(goal) {
        return Some(proof);
    }
    let (condition, rest) = conditions.split_first()?;
    let saved = Saved::new(cx);
    let mut arms = vec![];
    for tag in [false, true] {
        saved.restore(cx);
        let value = c(if tag { "Bool.true" } else { "Bool.false" });
        let guard = equality(c("Bool"), condition.clone(), value.clone());
        cx.parameters.push((u32::MAX, guard.clone()));
        cx.join_rewrites.push(opening::Rewrite {
            left: traits::shifted(condition, 1, 0),
            right: value,
            ty: c("Bool"),
            equation: Term::Bound { index: 0 },
            level: 1,
            parameters: cx.parameters.len(),
        });
        let remaining = rest
            .iter()
            .map(|t| traits::shifted(t, 1, 0))
            .collect::<Vec<_>>();
        let proof = proof_by_join_cases(cx, &traits::shifted(goal, 1, 0), &remaining);
        saved.restore(cx);
        arms.push(lam(guard, proof?));
    }
    let motive = lam(
        c("Bool"),
        pi(
            equality(
                c("Bool"),
                traits::shifted(condition, 1, 0),
                Term::Bound { index: 0 },
            ),
            traits::shifted(goal, 2, 0),
        ),
    );
    let proof = app(
        apps(
            cu("Bool.rec", vec![0]),
            [motive, arms.remove(0), arms.remove(0), condition.clone()],
        ),
        apps(cu("Eq.refl", vec![1]), [c("Bool"), condition.clone()]),
    );
    cx.check(proof.clone(), goal.clone()).then_some(proof)
}
/// Transport the outer constructor equation along the equation from the
/// nested case. The captured field is a distinct telescope variable, so
/// rewriting it cannot change a sibling with the same runtime value.
fn nested_equation(state: &PointState, inner: usize, payload: &str) -> Option<Term> {
    use proverb_core::typed_postcondition::control::Origin;
    let binders = &state.binders;
    let position = |i: usize| (binders.len() - 1 - i) as u32;
    let domain = |i: usize| traits::shifted(&binders[i].domain, position(i) + 1, 0);
    let variable = |i: usize| Term::Bound { index: position(i) };
    let field = binders[..inner].iter().rposition(
        |b| matches!(&b.origin, Origin::EnumPayload { name: Some(n), .. } if n == payload),
    )?;
    let outer = (field + 1..inner).find(|&i| {
        binders[i].path == binders[field].path && matches!(binders[i].origin, Origin::EnumGuard(_))
    })?;
    let equation = domain(inner);
    let (head, args) = spine(&equation);
    let [model, left, right] = args.as_slice() else {
        return None;
    };
    if *head != cu("Eq", vec![1]) || *left != variable(field) {
        return None;
    }
    let rewrite = opening::Rewrite {
        left: left.clone(),
        right: right.clone(),
        ty: model.clone(),
        equation: variable(inner),
        level: 1,
        parameters: binders.len(),
    };
    Some(rewrite.rewrite(&domain(outer), variable(outer), 0))
}

impl Replay<'_, '_> {
    fn unwind(
        &self,
        cx: &mut Context<'_>,
        view: &mut SourceContext,
        scopes: &mut SourceScopes,
        owner: u32,
        state: &PointState,
    ) -> Result<()> {
        if !view.scopes.contains(&owner) {
            return Err(unsupported(
                self.block,
                "a loop transfer without its outer proof scope",
            ));
        }
        while view.scopes.last().copied() != Some(owner) {
            let (scope, values, rewrites) = scopes.pop().ok_or_else(|| {
                unsupported(self.block, "a loop transfer with missing lexical cleanup")
            })?;
            view.event(&mut cx.environment, state, &EventKind::Leave(scope))
                .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
            cx.local_values.truncate(values);
            cx.rewrites.truncate(rewrites);
        }
        Ok(())
    }
    fn arm_proof_names<'b>(
        &'b self,
        binder: &'b proverb_core::typed_postcondition::control::Binder,
    ) -> impl Iterator<Item = u32> + 'b {
        use proverb_core::typed_postcondition::control::Origin;
        let tag = match &binder.origin {
            Origin::EnumGuard(tag) => Some(tag.as_str()),
            Origin::BranchGuard(true) => Some("true"),
            Origin::BranchGuard(false) => Some("false"),
            _ => None,
        };
        tag.into_iter().flat_map(move |tag| {
            self.sites
                .match_names
                .get(&binder.path)
                .and_then(|names| match names {
                    PatternNames::Cases(names) => Some(names),
                    PatternNames::ScalarEquality(_) | PatternNames::NestedCases { .. } => None,
                })
                .into_iter()
                .flatten()
                .filter_map(move |(variant, name)| (variant == tag).then_some(*name))
        })
    }

    fn binder_source(
        &self,
        cx: &Context<'_>,
        binder: &proverb_core::typed_postcondition::control::Binder,
    ) -> Option<u32> {
        match &binder.origin {
            Origin::ResourceProof(name) | Origin::ResourceValue(name) => {
                cx.resource_proof_sources.get(name).copied()
            }
            _ => self.arm_proof_names(binder).next(),
        }
    }

    fn visible(&self, cx: &mut Context<'_>, view: &SourceContext) {
        let depth = cx.parameters.len();
        // Prefer the most recent visible guarantee, as the ordinary telescope
        // search does. Oldest-first search repeatedly rechecks unrelated deep
        // contexts in long call/proof sequences.
        let facts = view
            .facts
            .iter()
            .rev()
            // Named bindings are already candidates through local_values.
            // Searching them here too repeats normalization of large proofs.
            .filter(|f| f.origin.binding().is_none())
            .map(|f| f.proof.clone())
            .chain((0..self.initial).rev().map(|i| Term::Bound {
                index: (depth - 1 - i) as u32,
            }))
            .collect();
        cx.visible_facts = Some((depth, facts));
    }
    fn bind_proof_inputs(&self, cx: &mut Context<'_>, state: &PointState) {
        let f = &cx.checked.sigs.fns[cx.function_id().0 as usize];
        if !crate::has_proof_inputs(f) {
            return;
        }
        let Some((position, binder)) = state.binders.iter().enumerate().find(|(_, binder)| {
            binder.origin == proverb_core::typed_postcondition::control::Origin::EntryRequirement
        }) else {
            return;
        };
        let index = (state.binders.len() - 1 - position) as u32;
        let mut witness = Term::Bound { index };
        let mut ty = runtime::substitute_binders(&traits::shifted(&binder.domain, index + 1, 0));
        // The declaration conjoins proof arguments in order, followed by any
        // written requirement. Peel only these outer pairs: a parameter's
        // own proposition may itself be a conjunction.
        let decl = cx.resolved.world.file(f.file).parsed.tree.node(f.node);
        let proofs = f
            .params
            .iter()
            .filter(|p| p.proof_type.is_some())
            .rev()
            .map(|p| Some(p.decl));
        let needs = decl.child(K::Needs).is_some_and(has_proof_item);
        let mut components = needs.then_some(None).into_iter().chain(proofs).peekable();
        while let Some(name) = components.next() {
            let proof = if components.peek().is_some() {
                let (head, parts) = spine(&ty);
                let [left, right] = parts.as_slice() else {
                    return;
                };
                if *head != c("And") {
                    return;
                }
                let args = [left.clone(), right.clone(), witness];
                witness = apps(c("And.left"), args.clone());
                ty = left.clone();
                apps(c("And.right"), args)
            } else {
                witness.clone()
            };
            if let Some(name) = name {
                cx.runtime_values.insert(
                    name,
                    sequence::RuntimeValue::Available(proof, cx.parameters.len()),
                );
            }
        }
    }
    fn runtime(&self, cx: &mut Context<'_>, state: &PointState) {
        cx.runtime_values.clear();
        self.bind_proof_inputs(cx, state);
        // Several source patterns can test the same tag and bind different
        // proof names. Resolution keeps their scopes distinct. At this point
        // they denote exactly the equation introduced by the checked split.
        if !self.sites.match_names.is_empty() {
            for (index, binder) in state.binders.iter().enumerate() {
                use proverb_core::typed_postcondition::control::Origin;
                if let Origin::EnumGuard(tag) = &binder.origin
                    && let Some(PatternNames::NestedCases { payload, names }) =
                        self.sites.match_names.get(&binder.path)
                    && let Some(proof) = nested_equation(state, index, payload)
                {
                    for (_, name) in names.iter().filter(|(variant, _)| variant == tag) {
                        cx.runtime_values.insert(
                            *name,
                            sequence::RuntimeValue::Available(proof.clone(), cx.parameters.len()),
                        );
                    }
                }
                if binder.origin == Origin::BranchGuard(true)
                    && let Some(PatternNames::ScalarEquality(names)) =
                        self.sites.match_names.get(&binder.path)
                    && let Some(facts) = index.checked_sub(1).and_then(|i| state.binders.get(i))
                    && facts.origin == Origin::ComparisonFacts
                {
                    // The checked equality primitive gives a pair of implications.
                    // Apply the positive one to this branch's actual Boolean proof.
                    let guard = (state.binders.len() - 1 - index) as u32;
                    let domain = traits::shifted(&facts.domain, guard + 2, 0);
                    let (head, parts) = spine(&domain);
                    if let [yes, no] = parts.as_slice()
                        && *head == c("And")
                    {
                        let witness = apps(
                            c("And.left"),
                            [
                                yes.clone(),
                                no.clone(),
                                Term::Bound { index: guard + 1 },
                                Term::Bound { index: guard },
                            ],
                        );
                        for name in names {
                            cx.runtime_values.insert(
                                *name,
                                sequence::RuntimeValue::Available(
                                    witness.clone(),
                                    cx.parameters.len(),
                                ),
                            );
                        }
                    }
                }
                for name in self.arm_proof_names(binder).skip(1) {
                    let value = Term::Bound {
                        index: (state.binders.len() - 1 - index) as u32,
                    };
                    cx.runtime_values.insert(
                        name,
                        sequence::RuntimeValue::Available(value, cx.parameters.len()),
                    );
                }
            }
        }
        let holders = state
            .locals
            .iter()
            .filter_map(|(alias, capture)| {
                capture
                    .exclusive_parent
                    .as_deref()
                    .map(|parent| (parent, alias))
            })
            .collect::<BTreeMap<_, _>>();
        for (token, name) in &self.sites.locals {
            let value = match state.locals.get(name) {
                Some(c) if c.readable => c
                    .value
                    .as_ref()
                    .map_or(sequence::RuntimeValue::Uninitialized, |v| {
                        sequence::RuntimeValue::Available(v.clone(), cx.parameters.len())
                    }),
                Some(c) if c.value.is_some() => {
                    let at = c.unavailable_at.and_then(|at| {
                        self.sites
                            .origins
                            .iter()
                            .find(|(range, _)| range.contains(&at))
                            .map(|(_, span)| *span)
                    });
                    sequence::RuntimeValue::Moved(
                        at.unwrap_or(
                            cx.resolved
                                .world
                                .file(cx.file)
                                .parsed
                                .tree
                                .node(*token)
                                .span(),
                        ),
                    )
                }
                _ if let Some(alias) = holders.get(name.as_str())
                    && let Some((decl, _)) =
                        self.sites.locals.iter().find(|(_, local)| *local == *alias) =>
                {
                    let tree = &cx.resolved.world.file(cx.file).parsed.tree;
                    sequence::RuntimeValue::HeldBy(tree.node(*decl).span())
                }
                _ => sequence::RuntimeValue::Uninitialized,
            };
            cx.runtime_values.insert(*token, value);
        }
    }
    fn forget_call_arguments(&self, view: &mut SourceContext, arguments: &[u32]) {
        if !self.sites.captures.is_empty() {
            view.facts
                .retain(|f| !matches!(f.origin, FactOrigin::Named(id) if arguments.contains(&id)));
        }
    }

    fn capture_argument(&self, cx: &mut Context<'_>, node: u32) -> Result<(Term, Term)> {
        let source = cx.resolved.world.file(cx.file).parsed.tree.node(node);
        let value = cx.expr(source)?;
        let ty = cx.infer(value.clone(), source)?;
        if !cx.check(ty.clone(), Term::Sort { level: 0 }) {
            return Err(cx.mismatch(source));
        }
        Ok((ty, value))
    }

    /// The direct call's Core transition has already substituted the actual
    /// argument models into its premise. Split exactly the conjunctions
    /// introduced by the declaration, preserving conjunction-valued inputs.
    fn call_proof(
        &self,
        cx: &mut Context<'_>,
        goal: &Term,
        arguments: &[u32],
        needs: bool,
        view: &SourceContext,
    ) -> Result<Term> {
        let mut left = runtime::substitute_binders(goal);
        let mut pairs = vec![];
        let mut slots = arguments
            .iter()
            .copied()
            .map(Some)
            .chain(needs.then_some(None))
            .rev();
        let mut slot = slots
            .next()
            .ok_or_else(|| unsupported(self.block, "an empty call proof list"))?;
        for next in slots {
            let (head, parts) = spine(&left);
            let [a, b] = parts.as_slice() else {
                return Err(unsupported(
                    self.block,
                    "a call requirement with the wrong proof inputs",
                ));
            };
            if *head != c("And") {
                return Err(unsupported(
                    self.block,
                    "a call requirement with the wrong proof inputs",
                ));
            }
            pairs.push((a.clone(), b.clone(), slot));
            left = a.clone();
            slot = next;
        }
        let mut witness = |argument: Option<u32>, goal: &Term| {
            if let Some(node) = argument {
                let source = cx.resolved.world.file(cx.file).parsed.tree.node(node);
                if self.sites.captures.contains(&node) {
                    let fact = view
                        .facts
                        .iter()
                        .find(|f| f.origin == FactOrigin::Named(node))
                        .ok_or_else(|| {
                            unsupported(
                                source,
                                "a proof argument missing from its evaluation scope",
                            )
                        })?;
                    cx.convert(fact.proof.clone(), goal)
                        .ok_or_else(|| cx.mismatch(source))
                } else {
                    cx.logical_value(source, goal, source)
                }
            } else {
                cx.proof(goal)
                    .ok_or_else(|| unsupported(self.block, "an unproved written call requirement"))
            }
        };
        let mut proof = witness(slot, &left)?;
        for (a, b, slot) in pairs.into_iter().rev() {
            let right = witness(slot, &b)?;
            proof = apps(c("And.intro"), [a, b, proof, right]);
        }
        Ok(proof)
    }

    fn resource_proof(&self, cx: &mut Context<'_>, node: u32, goal: &Term) -> Result<Term> {
        let argument = cx.resolved.world.file(cx.file).parsed.tree.node(node);
        cx.logical_value(argument, goal, argument)
    }

    fn steps(
        &mut self,
        cx: &mut Context<'_>,
        steps: Steps<'_>,
        mut view: SourceContext,
        mut scopes: SourceScopes,
    ) -> Result<Certificate> {
        enum Frame {
            Intro(Term),
            Check(Term, Term),
            SharedCheck(usize),
            ResourceRequirement(Term, Recipe),
        }
        let mut frames = vec![];
        let mut result = None;
        let mut shared_return = None;
        let mut pending_call = None;
        let mut pending_resource = None;
        for step in steps.iter() {
            if pending_call.is_some() && !matches!(step, Step::Split(..)) {
                return Err(unsupported(
                    self.block,
                    "explicit witnesses without a matching call requirement",
                ));
            }
            if pending_resource.is_some() && !matches!(step, Step::ResourceRequirement(..)) {
                return Err(unsupported(
                    self.block,
                    "a resource witness without its obligation",
                ));
            }
            match step {
                Step::Intro(binder) => {
                    let name = self.binder_source(cx, binder);
                    cx.parameters
                        .push((name.unwrap_or(u32::MAX), binder.domain.clone()));
                    view.intro(binder)
                        .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                    frames.push(Frame::Intro(binder.domain.clone()));
                }
                Step::Point(at, state) => {
                    self.runtime(cx, state);
                    for (event_index, event) in self.events.get(at).into_iter().flatten().copied() {
                        self.consumed += 1;
                        let shared = if self.first_fork.is_some_and(|first| event_index >= first) {
                            let hole = self.shared.len();
                            self.shared.push(SharedSite {
                                point: SourcePoint {
                                    id: event_index as u32,
                                    boundary: at.clone(),
                                    state: state.clone(),
                                    source: view.clone(),
                                },
                                saved: Saved::new(cx),
                                scopes: scopes.clone(),
                                event_index,
                                event,
                                goal: None,
                                hole,
                            });
                            Some(hole)
                        } else {
                            None
                        };
                        match event {
                            ProofEvent::Enter { parent, scope } => {
                                view.event(
                                    &mut cx.environment,
                                    state,
                                    &EventKind::Enter {
                                        parent: *parent,
                                        scope: *scope,
                                    },
                                )
                                .map_err(|e| {
                                    Box::new(codes::core_rejected(self.block.span(), &e))
                                })?;
                                scopes.push((*scope, cx.local_values.len(), cx.rewrites.len()));
                            }
                            ProofEvent::Leave(scope) => {
                                view.event(&mut cx.environment, state, &EventKind::Leave(*scope))
                                    .map_err(|e| {
                                        Box::new(codes::core_rejected(self.block.span(), &e))
                                    })?;
                                let (expected, values, rewrites) =
                                    scopes.pop().ok_or_else(|| {
                                        unsupported(
                                            self.block,
                                            "a proof scope without its lexical entry",
                                        )
                                    })?;
                                if expected != *scope {
                                    return Err(unsupported(
                                        self.block,
                                        "a mismatched proof scope",
                                    ));
                                }
                                cx.local_values.truncate(values);
                                cx.rewrites.truncate(rewrites);
                            }
                            ProofEvent::Statement(node)
                            | ProofEvent::Export {
                                statement: node, ..
                            } => {
                                if let Some(hole) = shared {
                                    frames.push(Frame::SharedCheck(hole));
                                    continue;
                                }
                                self.visible(cx, &view);
                                let statement =
                                    cx.resolved.world.file(cx.file).parsed.tree.node(*node);
                                let (ty, value) = if let ProofEvent::Export {
                                    value, target, ..
                                } = event
                                {
                                    let expression =
                                        cx.resolved.world.file(cx.file).parsed.tree.node(*value);
                                    let checked = cx.exported_proof(statement, expression)?;
                                    if statement.kind() == K::LetStmt {
                                        // Raw replay carries bindings in local_values; initial_join
                                        // later derives their owners from the lexical stack.
                                        let mut validation = view.clone();
                                        validation
                                            .event(
                                                &mut cx.environment,
                                                state,
                                                &exports::event(
                                                    statement,
                                                    *target,
                                                    checked.0.clone(),
                                                    checked.1.clone(),
                                                )?,
                                            )
                                            .map_err(|e| {
                                                Box::new(codes::core_rejected(statement.span(), &e))
                                            })?;
                                    }
                                    exports::retain_binding(cx, &mut scopes, *target, statement)?;
                                    checked
                                } else {
                                    cx.logical_statement(statement)?
                                };
                                cx.check_erased_statement(statement, &ty)?;
                                frames.push(Frame::Check(ty, value));
                            }
                            ProofEvent::MatchNames(_)
                            | ProofEvent::Locate(_)
                            | ProofEvent::EndLocation(_) => {
                                return Err(unsupported(
                                    self.block,
                                    "arithmetic proof code in a typed proof plan",
                                ));
                            }
                            ProofEvent::CaptureArgument(node) => {
                                if let Some(hole) = shared {
                                    frames.push(Frame::SharedCheck(hole));
                                } else {
                                    self.visible(cx, &view);
                                    let (ty, proof) = self.capture_argument(cx, *node)?;
                                    view.event(
                                        &mut cx.environment,
                                        state,
                                        &EventKind::BoundProof {
                                            id: *node,
                                            ty: ty.clone(),
                                            proof: proof.clone(),
                                        },
                                    )
                                    .map_err(|e| {
                                        Box::new(codes::core_rejected(self.block.span(), &e))
                                    })?;
                                    frames.push(Frame::Check(ty, proof));
                                }
                            }
                            ProofEvent::CallProofs { proofs, .. } => {
                                if pending_call.replace((proofs, shared)).is_some() {
                                    return Err(unsupported(
                                        self.block,
                                        "two sets of witnesses for the same call",
                                    ));
                                }
                            }
                            ProofEvent::ResourceRequirement(node) => {
                                if pending_resource.replace((*node, shared)).is_some() {
                                    return Err(unsupported(
                                        self.block,
                                        "two source witnesses for a resource obligation",
                                    ));
                                }
                            }
                            ProofEvent::Return => shared_return = shared,
                            ProofEvent::Fork(_)
                            | ProofEvent::Arm(..)
                            | ProofEvent::EnumArm(..)
                            | ProofEvent::Join(_) => {}
                            ProofEvent::LoopEntry { .. }
                            | ProofEvent::LoopHead(_)
                            | ProofEvent::LoopExit(_) => {
                                if !self.loop_mode {
                                    return Err(unsupported(
                                        self.block,
                                        "loop events in a non-loop proof plan",
                                    ));
                                }
                            }
                            ProofEvent::LoopJump { node, backedge } => {
                                if !self.loop_mode {
                                    return Err(unsupported(
                                        self.block,
                                        "loop transfer in a non-loop proof plan",
                                    ));
                                }
                                let owner = *self.loop_owners.get(node).ok_or_else(|| {
                                    unsupported(
                                        self.block,
                                        "a loop transfer without its source declaration",
                                    )
                                })?;
                                self.unwind(cx, &mut view, &mut scopes, owner, state)?;
                                if *backedge {
                                    shared_return = shared;
                                }
                            }
                        }
                    }
                }
                Step::ResourceRequirement(site, goal) => {
                    let (node, shared) = pending_resource
                        .take()
                        .filter(|(node, _)| site.parse() == Ok(*node))
                        .ok_or_else(|| {
                            unsupported(
                                self.block,
                                "a resource proof obligation without its source argument",
                            )
                        })?;
                    let proof = if let Some(hole) = shared {
                        self.shared[hole].goal = Some(goal.clone());
                        Recipe::Hole(hole)
                    } else {
                        self.visible(cx, &view);
                        Recipe::Value(self.resource_proof(cx, node, goal)?)
                    };
                    frames.push(Frame::ResourceRequirement(goal.clone(), proof));
                }
                Step::Split(yes, no) => {
                    let saved = Saved::new(cx);
                    let left = if let Some((proofs, shared)) = pending_call.take() {
                        let mut premise = yes.iter();
                        let (Some(Step::Goal(goal)), None) = (premise.next(), premise.next())
                        else {
                            return Err(unsupported(
                                self.block,
                                "explicit witnesses on a non-call split",
                            ));
                        };
                        let proof = if let Some(hole) = shared {
                            self.shared[hole].goal = Some(goal.clone());
                            Recipe::Hole(hole)
                        } else {
                            self.visible(cx, &view);
                            Recipe::Value(self.call_proof(
                                cx,
                                goal,
                                &proofs.arguments,
                                proofs.written_requirement,
                                &view,
                            )?)
                        };
                        self.forget_call_arguments(&mut view, &proofs.arguments);
                        Certificate {
                            goal: goal.clone(),
                            proof,
                        }
                    } else {
                        self.steps(cx, yes, view.clone(), scopes.clone())?
                    };
                    saved.restore(cx);
                    let right = self.steps(cx, no, view.clone(), scopes.clone())?;
                    saved.restore(cx);
                    result = Some(Certificate {
                        goal: apps(c("And"), [left.goal.clone(), right.goal.clone()]),
                        proof: Recipe::Pair(
                            left.goal,
                            right.goal,
                            Box::new(left.proof),
                            Box::new(right.proof),
                        ),
                    });
                }
                Step::Goal(goal) => {
                    self.visible(cx, &view);
                    let proof = if let Some(hole) = shared_return.take() {
                        self.shared[hole].goal = Some(goal.clone());
                        Recipe::Hole(hole)
                    } else {
                        // A terminal obligation (including False at a diverging call)
                        // uses the equations in this lexical source view.
                        let (equations, conditions) =
                            self.join_equations(&view, cx.parameters.len())?;
                        cx.join_rewrites = equations;
                        cx.join_conditions =
                            (!conditions.is_empty()).then_some((cx.parameters.len(), conditions));
                        Recipe::Value(cx.proof(goal).ok_or_else(|| {
                            Box::new(codes::postcondition_proof(
                                self.gives.span(),
                                self.gives.text(cx.text),
                                self.block.span(),
                            ))
                        })?)
                    };
                    result = Some(Certificate {
                        goal: goal.clone(),
                        proof,
                    });
                }
                Step::Loop {
                    cutpoint,
                    head_binders,
                    body,
                } => {
                    let hole = self
                        .shared
                        .iter()
                        .rev()
                        .find(|s| {
                            matches!(s.event, ProofEvent::LoopEntry { .. })
                                && s.point.boundary.path == cutpoint.path
                        })
                        .map(|s| s.hole)
                        .ok_or_else(|| {
                            unsupported(self.block, "a loop without its exact source entry")
                        })?;
                    let goal = proverb_core::typed_postcondition::loops::exists_invariant(
                        cutpoint.invariant_type.clone(),
                        apps(
                            c("And"),
                            [cutpoint.entry_goal.clone(), cutpoint.head_goal.clone()],
                        ),
                    )
                    .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                    self.shared[hole].goal = Some(goal.clone());
                    self.loop_entries.insert(hole, cutpoint.clone());
                    let saved = Saved::new(cx);
                    cx.parameters
                        .push((u32::MAX, cutpoint.invariant_type.clone()));
                    view.intro(&proverb_core::typed_postcondition::control::Binder {
                        path: cutpoint.path.clone(),
                        origin: proverb_core::typed_postcondition::control::Origin::LoopInvariant(
                            cutpoint.label.clone(),
                        ),
                        domain: cutpoint.invariant_type.clone(),
                    })
                    .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                    for binder in head_binders {
                        cx.parameters.push((
                            self.arm_proof_names(binder).next().unwrap_or(u32::MAX),
                            binder.domain.clone(),
                        ));
                        view.intro(binder)
                            .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                    }
                    let inner = self.steps(cx, body, view.clone(), scopes.clone())?;
                    saved.restore(cx);
                    result = Some(Certificate {
                        goal: goal.clone(),
                        proof: Recipe::Loop {
                            hole,
                            goal,
                            head_domains: head_binders.iter().map(|b| b.domain.clone()).collect(),
                            body: Box::new(inner.proof),
                        },
                    });
                }
                Step::Jump { jump, continuation } => {
                    use proverb_core::typed_postcondition::loops::trace::JumpKind;
                    let site = self
                        .shared
                        .iter()
                        .rev()
                        .find(|s| {
                            matches!(s.event, ProofEvent::LoopJump { .. })
                                && s.point.boundary.path == jump.path
                        })
                        .ok_or_else(|| {
                            unsupported(
                                self.block,
                                "a loop transfer without its exact source boundary",
                            )
                        })?;
                    let ProofEvent::LoopJump { node, backedge } = site.event else {
                        unreachable!()
                    };
                    if *backedge != (jump.kind == JumpKind::Continue) || !self.loop_entries.iter().any(|(hole,entry)| {
                        matches!(self.shared[*hole].event,ProofEvent::LoopEntry {node:n,..} if n == node) && entry.path == jump.target_path && entry.label == jump.label
                    }) {
                        return Err(unsupported(self.block,"a loop transfer with a different actual target"));
                    }
                    self.loop_jumps.insert(site.hole, jump.clone());
                    result = Some(match (jump.kind, continuation) {
                        (JumpKind::Break, Some(body)) => {
                            self.steps(cx, body, view.clone(), scopes.clone())?
                        }
                        (JumpKind::Continue, None) => {
                            let hole = shared_return.take().ok_or_else(|| {
                                unsupported(
                                    self.block,
                                    "a loop backedge without its source boundary",
                                )
                            })?;
                            self.shared[hole].goal = Some(jump.goal.clone());
                            Certificate {
                                goal: jump.goal.clone(),
                                proof: Recipe::Hole(hole),
                            }
                        }
                        _ => {
                            return Err(unsupported(
                                self.block,
                                "a loop transfer with the wrong continuation",
                            ));
                        }
                    });
                }
            }
        }
        if pending_call.is_some() {
            return Err(unsupported(
                self.block,
                "a witness after the last checked call",
            ));
        }
        if pending_resource.is_some() {
            return Err(unsupported(
                self.block,
                "a resource witness without its obligation",
            ));
        }
        let mut certificate = result
            .ok_or_else(|| unsupported(self.block, "a source proof path without a return"))?;
        for frame in frames.into_iter().rev() {
            match frame {
                Frame::Intro(domain) => {
                    certificate.goal = pi(domain.clone(), certificate.goal);
                    certificate.proof = Recipe::Intro(domain, Box::new(certificate.proof));
                }
                Frame::Check(ty, value) => {
                    certificate.proof = Recipe::Check(ty, value, Box::new(certificate.proof))
                }
                Frame::ResourceRequirement(goal, proof) => {
                    certificate.proof = Recipe::Pair(
                        goal.clone(),
                        certificate.goal.clone(),
                        Box::new(proof),
                        Box::new(certificate.proof),
                    );
                    certificate.goal = apps(c("And"), [goal, certificate.goal]);
                }
                Frame::SharedCheck(hole) => {
                    certificate.proof = Recipe::SharedCheck(hole, Box::new(certificate.proof))
                }
            }
        }
        Ok(certificate)
    }
    fn initial_join(
        &self,
        cx: &mut Context<'_>,
        sites: &[&SharedSite<'_>],
    ) -> Result<(join::FlowState, SourceScopes)> {
        let mut points = vec![];
        for site in sites {
            site.saved.restore(cx);
            let mut point = site.point.clone();
            for (index, (token, value, depth)) in site.saved.values.iter().enumerate() {
                let proof = traits::shifted(value, (site.saved.parameters.len() - depth) as u32, 0);
                let ty = cx.infer(proof.clone(), self.block)?;
                let origin = if *token == u32::MAX {
                    FactOrigin::Anonymous(index as u32)
                } else if cx.snapshot_bindings.contains(token) {
                    FactOrigin::NamedValue(*token)
                } else {
                    FactOrigin::Named(*token)
                };
                point.source.facts.push(Fact {
                    origin,
                    owner: site
                        .scopes
                        .iter()
                        .rev()
                        .find(|(_, start, _)| index >= *start)
                        .map_or(0, |(owner, _, _)| *owner),
                    ty,
                    proof,
                });
            }
            points.push(point);
        }
        let common = points.iter().fold(points[0].state.binders.len(), |n, p| {
            points[0].state.binders[..n]
                .iter()
                .zip(&p.state.binders)
                .take_while(|(a, b)| a == b)
                .count()
        });
        let joined = join::merge_named(&mut cx.environment, &points).map_err(|_| {
            unsupported(
                self.block,
                "proof code at a join with differing captured values",
            )
        })?;
        let depth = joined.point.state.domains.len();
        let extra = depth - common;
        let convert = |term: &Term, old_depth: usize| {
            join::lower(term, old_depth - common).map(|t| traits::shifted(&t, extra as u32, 0))
        };
        let mut rewrites = None;
        for site in sites {
            let converted = site
                .saved
                .rewrites
                .iter()
                .map(|r| {
                    let convert_old = |t: &Term| {
                        convert(
                            &traits::shifted(
                                t,
                                (site.saved.parameters.len() - r.parameters) as u32,
                                0,
                            ),
                            site.saved.parameters.len(),
                        )
                    };
                    Ok(opening::Rewrite {
                        left: convert_old(&r.left)?,
                        right: convert_old(&r.right)?,
                        ty: convert_old(&r.ty)?,
                        equation: convert_old(&r.equation)?,
                        level: r.level,
                        parameters: depth,
                    })
                })
                .collect::<std::result::Result<Vec<_>, String>>()
                .map_err(|_| {
                    unsupported(self.block, "a shared rewrite with branch-private captures")
                })?;
            if rewrites.is_none() {
                rewrites = Some(converted);
            } else if rewrites.as_ref() != Some(&converted) {
                return Err(unsupported(
                    self.block,
                    "different rewrite scopes at a shared return",
                ));
            }
        }
        sites[0].saved.restore(cx);
        cx.parameters = joined
            .point
            .state
            .domains
            .iter()
            .enumerate()
            .map(|(i, t)| {
                (
                    if i < self.initial {
                        sites[0].saved.parameters[i].0
                    } else {
                        self.binder_source(cx, &joined.point.state.binders[i])
                            .unwrap_or(u32::MAX)
                    },
                    t.clone(),
                )
            })
            .collect();
        cx.local_values = joined
            .point
            .source
            .facts
            .iter()
            .filter_map(|f| {
                let token = f.origin.binding()?;
                (!self.sites.captures.contains(&token)).then(|| (token, f.proof.clone(), depth))
            })
            .collect();
        cx.rewrites = rewrites.unwrap_or_default();
        let scopes = sites[0]
            .scopes
            .iter()
            .map(|(scope, values, rewrites)| {
                let outer = &sites[0].saved.values[..*values];
                let count = cx
                    .local_values
                    .iter()
                    .filter(|(token, _, _)| outer.iter().any(|(t, _, _)| t == token))
                    .count();
                (*scope, count, *rewrites)
            })
            .collect();
        Ok((
            join::FlowState {
                joined,
                predecessors: points,
            },
            scopes,
        ))
    }
    fn join_equations(
        &self,
        view: &SourceContext,
        depth: usize,
    ) -> Result<(Vec<opening::Rewrite>, Vec<Term>)> {
        let mut conditions = vec![];
        let mut equations = vec![];
        for fact in &view.facts {
            if !matches!(
                fact.origin,
                FactOrigin::JoinValue(..)
                    | FactOrigin::Runtime {
                        origin: proverb_core::typed_postcondition::control::Origin::EnumGuard(_)
                            | proverb_core::typed_postcondition::control::Origin::BranchGuard(_),
                        ..
                    }
            ) {
                continue;
            }
            let (head, args) = spine(&fact.ty);
            if head != &cu("Eq", vec![1]) {
                return Err(unsupported(self.block, "a malformed control-flow equation"));
            }
            let [model, left, right] = args.as_slice() else {
                return Err(unsupported(self.block, "a malformed control-flow equation"));
            };
            if let Some(condition) = join::conditional_value_test(right)
                && !conditions.contains(condition)
            {
                conditions.push(condition.clone());
            }
            equations.push(opening::Rewrite {
                left: left.clone(),
                right: right.clone(),
                ty: model.clone(),
                equation: fact.proof.clone(),
                level: 1,
                parameters: depth,
            });
        }

        Ok((equations, conditions))
    }
    fn shared_proofs(
        &self,
        cx: &mut Context<'_>,
        controller: &mut loops::Controller,
    ) -> Result<Vec<Option<(Term, Term)>>> {
        let mut holes = vec![None; self.shared.len()];
        let mut groups = BTreeMap::<usize, Vec<&SharedSite<'_>>>::new();
        for site in &self.shared {
            groups.entry(site.event_index).or_default().push(site);
        }
        let mut flow: Option<join::FlowState> = None;
        let mut scopes = vec![];
        let mut branches = Vec::<Branch>::new();
        let mut started = false;
        for raw_sites in groups.values() {
            let normalized;
            let normalized_sites;
            let sites = if self.loop_mode {
                normalized = raw_sites
                    .iter()
                    .map(|s| controller.normalize(&mut cx.environment, s))
                    .collect::<std::result::Result<Vec<_>, _>>()
                    .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                normalized_sites = normalized.iter().collect::<Vec<_>>();
                &normalized_sites
            } else {
                raw_sites
            };
            let points = sites.iter().map(|s| s.point.clone()).collect::<Vec<_>>();
            let event = sites[0].event;
            let mut current = match *event {
                ProofEvent::LoopHead(node) => controller
                    .head(&mut cx.environment, node, points)
                    .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?,
                ProofEvent::LoopExit(node) => controller
                    .exit(cx, node, points, &mut scopes, &mut branches)
                    .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?,
                ProofEvent::Arm(id, _) | ProofEvent::EnumArm(id, _) => {
                    use proverb_core::typed_postcondition::control::Origin;
                    let expected = match event {
                        ProofEvent::Arm(_, tag) => Origin::BranchGuard(*tag),
                        ProofEvent::EnumArm(_, tag) => Origin::EnumGuard(tag.clone()),
                        _ => unreachable!(),
                    };
                    if points
                        .iter()
                        .any(|p| !p.state.binders.last().is_some_and(|b| b.origin == expected))
                    {
                        return Err(unsupported(
                            self.block,
                            "a source arm with the wrong control guard",
                        ));
                    }
                    let position = branches
                        .iter()
                        .rposition(|b: &Branch| b.id == id)
                        .ok_or_else(|| unsupported(self.block, "a source arm without its fork"))?;
                    if branches.len() > position + 1 && flow.is_some() {
                        return Err(unsupported(
                            self.block,
                            "an unfinished nested source branch",
                        ));
                    }
                    branches.truncate(position + 1);
                    let branch = branches.last_mut().unwrap();
                    if branch.started
                        && let Some(arm) = flow.take()
                    {
                        branch.arms.push(arm);
                    }
                    branch.started = true;
                    branch.saved.restore(cx);
                    scopes = branch.scopes.clone();
                    let initial = branch.initial.clone();
                    let entered = if matches!(event, ProofEvent::EnumArm(..)) {
                        initial.enter_enum_branch(&mut cx.environment, points)
                    } else {
                        initial.enter_branch(&mut cx.environment, points)
                    };
                    entered.map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?
                }
                ProofEvent::Join(id) => {
                    let position = branches
                        .iter()
                        .rposition(|b: &Branch| b.id == id)
                        .ok_or_else(|| unsupported(self.block, "a source join without its fork"))?;
                    if branches.len() > position + 1 && flow.is_some() {
                        return Err(unsupported(
                            self.block,
                            "an unfinished nested source branch",
                        ));
                    }
                    branches.truncate(position + 1);
                    let mut branch = branches.pop().unwrap();
                    if let Some(arm) = flow.take() {
                        branch.arms.push(arm);
                    }
                    let mut arms = vec![];
                    for arm in branch.arms {
                        let mut next = vec![];
                        for predecessor in &arm.predecessors {
                            let matches = points
                                .iter()
                                .filter(|p| p.state.binders.starts_with(&predecessor.state.binders))
                                .collect::<Vec<_>>();
                            let [point] = matches.as_slice() else {
                                return Err(unsupported(
                                    self.block,
                                    "an ambiguous continuing branch path",
                                ));
                            };
                            next.push((*point).clone());
                        }
                        arms.push(
                            arm.advance_straight(&mut cx.environment, next)
                                .map_err(|e| {
                                    Box::new(codes::core_rejected(self.block.span(), &e))
                                })?,
                        );
                    }
                    branch.saved.restore(cx);
                    scopes = branch.scopes;
                    join::join_continuations(&mut cx.environment, &arms, points)
                        .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?
                }
                _ => match flow.take() {
                    None if !started => {
                        let (initial, active) = self.initial_join(cx, sites)?;
                        scopes = active;
                        started = true;
                        initial
                    }
                    None => {
                        return Err(unsupported(
                            self.block,
                            "source proof code after a terminal path",
                        ));
                    }
                    Some(previous) => previous
                        .advance_straight(&mut cx.environment, points)
                        .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?,
                },
            };
            let depth = current.joined.point.state.domains.len();
            let initial_names = cx
                .parameters
                .iter()
                .take(self.initial)
                .map(|(id, _)| *id)
                .collect::<Vec<_>>();
            cx.parameters = current
                .joined
                .point
                .state
                .domains
                .iter()
                .enumerate()
                .map(|(i, d)| {
                    (
                        initial_names
                            .get(i)
                            .copied()
                            .or_else(|| {
                                self.binder_source(cx, &current.joined.point.state.binders[i])
                            })
                            .unwrap_or(u32::MAX),
                        d.clone(),
                    )
                })
                .collect();
            // Branch restoration recovers lexical binding order. The joined
            // context supplies their current, checked proof values; the saved
            // pre-fork values are only the old versions of mutable bindings.
            if matches!(
                event,
                ProofEvent::Arm(..)
                    | ProofEvent::EnumArm(..)
                    | ProofEvent::Join(_)
                    | ProofEvent::LoopHead(_)
                    | ProofEvent::LoopExit(_)
            ) {
                exports::restore_joined(
                    cx,
                    &mut scopes,
                    &current.joined.point,
                    &self.sites.captures,
                )?;
            }
            self.runtime(cx, &current.joined.point.state);
            self.visible(cx, &current.joined.point.source);
            match sites[0].event {
                ProofEvent::LoopEntry { .. } => {
                    controller.enter(self, cx, sites, &current, &scopes, branches.len())?
                }
                ProofEvent::LoopHead(_) | ProofEvent::LoopExit(_) => {}
                ProofEvent::LoopJump { .. } => {
                    controller.jump(self, cx, &mut scopes, current, sites, &mut holes)?;
                    flow = None;
                    continue;
                }
                ProofEvent::Fork(id) => branches.push(Branch {
                    id: *id,
                    initial: current.clone(),
                    saved: Saved::new(cx),
                    scopes: scopes.clone(),
                    arms: vec![],
                    started: false,
                }),
                ProofEvent::Arm(..) | ProofEvent::EnumArm(..) | ProofEvent::Join(_) => {}
                ProofEvent::Enter { parent, scope } => {
                    current
                        .event(
                            &mut cx.environment,
                            &EventKind::Enter {
                                parent: *parent,
                                scope: *scope,
                            },
                        )
                        .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                    scopes.push((*scope, cx.local_values.len(), cx.rewrites.len()));
                }
                ProofEvent::Leave(scope) => {
                    current
                        .event(&mut cx.environment, &EventKind::Leave(*scope))
                        .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                    let (expected, values, rewrites) = scopes.pop().ok_or_else(|| {
                        unsupported(self.block, "a shared proof scope without its entry")
                    })?;
                    if expected != *scope {
                        return Err(unsupported(self.block, "a mismatched shared proof scope"));
                    }
                    cx.local_values.truncate(values);
                    cx.rewrites.truncate(rewrites);
                }
                ProofEvent::CaptureArgument(_)
                | ProofEvent::Statement(_)
                | ProofEvent::Export { .. }
                | ProofEvent::CallProofs { .. }
                | ProofEvent::ResourceRequirement(_)
                | ProofEvent::Return => {
                    let (equations, conditions) =
                        self.join_equations(&current.joined.point.source, depth)?;
                    cx.join_rewrites = equations;
                    cx.join_conditions = (!conditions.is_empty()).then_some((depth, conditions));
                    let mut bound_value = false;
                    let checked = match sites[0].event {
                        ProofEvent::CaptureArgument(node) => self.capture_argument(cx, *node),
                        ProofEvent::Statement(node)
                        | ProofEvent::Export {
                            statement: node, ..
                        } => {
                            let statement = cx.resolved.world.file(cx.file).parsed.tree.node(*node);
                            let checked = if let ProofEvent::Export { value, target, .. } = event {
                                let expression =
                                    cx.resolved.world.file(cx.file).parsed.tree.node(*value);
                                let checked = cx.exported_proof(statement, expression);
                                if checked.is_ok() {
                                    exports::retain_binding(cx, &mut scopes, *target, statement)?;
                                }
                                checked
                            } else {
                                cx.logical_statement(statement)
                            };
                            checked.and_then(|(ty, proof)| {
                                bound_value = cx.check_erased_statement(statement, &ty)?;
                                Ok((ty, proof))
                            })
                        }
                        ProofEvent::Return
                        | ProofEvent::CallProofs { .. }
                        | ProofEvent::ResourceRequirement(_) => {
                            let goals = sites
                                .iter()
                                .map(|s| {
                                    s.goal.clone().ok_or_else(|| {
                                        unsupported(
                                            self.block,
                                            "a shared return without its actual goal",
                                        )
                                    })
                                })
                                .collect::<Result<Vec<_>>>()?;
                            let goal = join::abstract_images(&current.joined.edges, &goals)
                                .map_err(|_| {
                                    unsupported(
                                        self.block,
                                        "a shared return with an unrepresented result",
                                    )
                                })?;
                            match event {
                                ProofEvent::CallProofs { proofs, .. } => self
                                    .call_proof(
                                        cx,
                                        &goal,
                                        &proofs.arguments,
                                        proofs.written_requirement,
                                        &current.joined.point.source,
                                    )
                                    .map(|proof| (goal, proof)),
                                ProofEvent::ResourceRequirement(node) => self
                                    .resource_proof(cx, *node, &goal)
                                    .map(|proof| (goal, proof)),
                                _ => cx.proof(&goal).map(|proof| (goal, proof)).ok_or_else(|| {
                                    Box::new(codes::postcondition_proof(
                                        self.gives.span(),
                                        self.gives.text(cx.text),
                                        self.block.span(),
                                    ))
                                }),
                            }
                        }
                        _ => unreachable!(),
                    };
                    cx.join_rewrites.clear();
                    cx.join_conditions = None;
                    let (goal, proof) = checked?;
                    if let ProofEvent::CaptureArgument(node) = event {
                        current
                            .event(
                                &mut cx.environment,
                                &EventKind::BoundProof {
                                    id: *node,
                                    ty: goal.clone(),
                                    proof: proof.clone(),
                                },
                            )
                            .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                    }
                    if let ProofEvent::Statement(node)
                    | ProofEvent::Export {
                        statement: node, ..
                    } = event
                    {
                        let statement = cx.resolved.world.file(cx.file).parsed.tree.node(*node);
                        if let Some((token, _, _)) =
                            kept::assignment(cx.resolved, cx.file, statement)
                        {
                            join::replace_named(
                                &mut cx.environment,
                                &mut current.joined.point,
                                token,
                                goal.clone(),
                                proof.clone(),
                            )
                            .map_err(|e| Box::new(codes::core_rejected(statement.span(), &e)))?;
                        } else if let ProofEvent::Export { target, .. } = event {
                            if statement.kind() == K::LetStmt {
                                current
                                    .event(
                                        &mut cx.environment,
                                        &exports::event(
                                            statement,
                                            *target,
                                            goal.clone(),
                                            proof.clone(),
                                        )?,
                                    )
                                    .map_err(|e| {
                                        Box::new(codes::core_rejected(statement.span(), &e))
                                    })?;
                            }
                        } else if let Some(token) =
                            statement.child(K::IdentPat).and_then(|p| p.child(K::Ident))
                        {
                            let binding = if bound_value {
                                EventKind::BoundValue {
                                    id: token.index(),
                                    ty: goal.clone(),
                                    value: proof.clone(),
                                }
                            } else {
                                EventKind::BoundProof {
                                    id: token.index(),
                                    ty: goal.clone(),
                                    proof: proof.clone(),
                                }
                            };
                            current.event(&mut cx.environment, &binding).map_err(|e| {
                                Box::new(codes::core_rejected(statement.span(), &e))
                            })?;
                        }
                    }
                    let lemma = join::SourceLemma {
                        domains: current.joined.point.state.domains.clone(),
                        goal: goal.clone(),
                        proof,
                    };
                    let predecessors = current
                        .joined
                        .edges
                        .iter()
                        .zip(sites)
                        .map(|(edge, site)| {
                            let goal = match &site.goal {
                                Some(goal) => goal.clone(),
                                None => join::substitute(&edge.arguments, &goal).map_err(|e| {
                                    Box::new(codes::core_rejected(self.block.span(), &e))
                                })?,
                            };
                            Ok(join::Predecessor {
                                domains: edge.domains.clone(),
                                arguments: edge.arguments.clone(),
                                goal,
                            })
                        })
                        .collect::<Result<Vec<_>>>()?;
                    let instances = if bound_value {
                        join::instantiate_value(&mut cx.environment, &lemma, &predecessors)
                    } else {
                        join::instantiate(&mut cx.environment, &lemma, &predecessors)
                    }
                    .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                    for (site, instance) in sites.iter().zip(instances) {
                        holes[site.hole] = Some((instance.goal, instance.proof));
                    }
                }
                _ => {
                    return Err(unsupported(
                        self.block,
                        "legacy arithmetic code at a typed proof join",
                    ));
                }
            }
            if let ProofEvent::CallProofs { proofs, .. } = event {
                self.forget_call_arguments(&mut current.joined.point.source, &proofs.arguments);
            }
            flow = (!matches!(event, ProofEvent::Return)).then_some(current);
        }
        Ok(holes)
    }
}
pub(super) fn prove(
    cx: &mut Context<'_>,
    plan: &Plan,
    sites: &ProofSites,
    gives: Node<'_>,
    block: Node<'_>,
) -> Result<Term> {
    prove_steps(
        cx,
        Steps::Plain(&plan.steps),
        &plan.entry_domains,
        sites,
        gives,
        block,
        false,
    )
}
pub(super) fn prove_loops(
    cx: &mut Context<'_>,
    plan: &proverb_core::typed_postcondition::loops::trace::Plan,
    sites: &ProofSites,
    gives: Node<'_>,
    block: Node<'_>,
) -> Result<Term> {
    prove_steps(
        cx,
        Steps::Loops(&plan.report.steps),
        &plan.entry_domains,
        sites,
        gives,
        block,
        true,
    )
}
fn prove_steps(
    cx: &mut Context<'_>,
    steps: Steps<'_>,
    entry_domains: &[Term],
    sites: &ProofSites,
    gives: Node<'_>,
    block: Node<'_>,
    loop_mode: bool,
) -> Result<Term> {
    // A source site reached twice cannot be proved independently using private
    // facts from each predecessor. A checked source join supplies that later.
    fn count(steps: Steps<'_>, counts: &mut BTreeMap<Boundary, usize>) {
        for step in steps.iter() {
            match step {
                Step::Point(at, _) => *counts.entry(at.clone()).or_default() += 1,
                Step::Split(a, b) => {
                    count(a, counts);
                    count(b, counts);
                }
                Step::Loop { body, .. } => count(body, counts),
                Step::Jump {
                    continuation: Some(body),
                    ..
                } => count(body, counts),
                _ => {}
            }
        }
    }
    let mut counts = BTreeMap::new();
    count(steps, &mut counts);
    if sites.events.iter().any(|(at, _)| !counts.contains_key(at)) {
        return Err(unsupported(block, "a missing source proof boundary"));
    }
    if entry_domains
        != cx
            .parameters
            .iter()
            .map(|(_, d)| d.clone())
            .collect::<Vec<_>>()
    {
        return Err(unsupported(
            block,
            "this runtime proof's declaration context",
        ));
    }
    let saved = Saved::new(cx);
    let mut events: BTreeMap<Boundary, Vec<(usize, &ProofEvent)>> = BTreeMap::new();
    for (i, (at, event)) in sites.events.iter().enumerate() {
        events.entry(at.clone()).or_default().push((i, event));
    }
    let mut replay = Replay {
        sites,
        events,
        gives,
        block,
        initial: cx.parameters.len(),
        consumed: 0,
        first_fork: if loop_mode {
            Some(0)
        } else {
            sites
                .events
                .iter()
                .position(|(_, event)| matches!(event, ProofEvent::Fork(_)))
        },
        shared: vec![],
        loop_mode,
        loop_owners: sites
            .events
            .iter()
            .filter_map(|(_, e)| match e {
                ProofEvent::LoopEntry { node, owner } => Some((*node, *owner)),
                _ => None,
            })
            .collect(),
        loop_entries: BTreeMap::new(),
        loop_jumps: BTreeMap::new(),
    };
    let answer = replay
        .steps(cx, steps, SourceContext::default(), vec![])
        .and_then(|certificate| {
            let mut controller = loops::Controller::default();
            let holes = replay.shared_proofs(cx, &mut controller)?;
            if loop_mode {
                let images = (0..entry_domains.len())
                    .map(|i| Term::Bound {
                        index: (entry_domains.len() - 1 - i) as u32,
                    })
                    .collect::<Vec<_>>();
                loops::finish(
                    certificate.proof,
                    &holes,
                    &controller.solutions,
                    &mut cx.environment,
                    entry_domains,
                    &images,
                )
                .map_err(|e| Box::new(codes::core_rejected(block.span(), &e)))
            } else {
                Ok(certificate.proof.finish(&holes))
            }
        });
    saved.restore(cx);
    if answer.is_ok()
        && replay.consumed
            != sites
                .events
                .iter()
                .map(|(at, _)| counts.get(at).copied().unwrap_or(0))
                .sum::<usize>()
    {
        return Err(unsupported(
            block,
            "a source proof site missing from its runtime context",
        ));
    }
    answer
}
