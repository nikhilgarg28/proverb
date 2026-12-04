//! Source proof scopes over actual loop trace points. Invariant specialization
//! substitutes a checked predicate; entry, backedge and shared-exit evidence
//! must still reconstruct the ordinary core obligation.
use super::trace::{Cutpoint, Jump, JumpKind, Point};
use super::*;
use crate::typed_postcondition::control::{
    Binder, Boundary, EventKind, Fact, FactOrigin, Origin, Phase, SourceContext,
};
use crate::typed_postcondition::join;

fn check_point(env: &mut CheckedLogicEnv, point: &Point) -> Result<()> {
    let state = &point.state;
    if state.domains.len() != state.binders.len()
        || state
            .domains
            .iter()
            .zip(&state.binders)
            .any(|(domain, binder)| domain != &binder.domain)
    {
        return Err("loop source: point domains disagree with its telescope".into());
    }
    check_at(
        env,
        &state.domains,
        point.goal.clone(),
        Term::Sort { level: 0 },
    )?;
    let models = state.models.clone().into_iter().collect();
    for local in state.locals.values() {
        if let Some(value) = &local.value {
            let model = crate::runtime_model::captured(
                env,
                &state.domains,
                &models,
                &local.ty,
                Some(value),
            )?;
            check_at(env, &state.domains, value.clone(), model)?;
        }
    }
    Ok(())
}

pub struct Specialized {
    pub point: Point,
    /// Oldest original binder first, in the complete specialized telescope.
    pub images: Vec<Term>,
}

/// Replace exactly the selected invariant, including every dependent suffix
/// domain, current value, generic evidence and immutable entry capture.
pub fn specialize(
    env: &mut CheckedLogicEnv,
    point: &Point,
    path: &[usize],
    label: &str,
    predicate: &Term,
) -> Result<Specialized> {
    check_point(env, point)?;
    let matches = point
        .state
        .binders
        .iter()
        .enumerate()
        .filter(|(_, b)| b.path == path && b.origin == Origin::LoopInvariant(label.into()))
        .collect::<Vec<_>>();
    let [(at, binder)] = matches.as_slice() else {
        return Err("loop source: the exact invariant binder is absent or duplicated".into());
    };
    check_at(
        env,
        &point.state.domains[..*at],
        predicate.clone(),
        binder.domain.clone(),
    )?;
    let mut binders = point.state.binders[..*at].to_vec();
    let mut images = (0..*at)
        .map(|i| Term::Bound {
            index: (*at - 1 - i) as u32,
        })
        .collect::<Vec<_>>();
    images.push(predicate.clone());
    for binder in &point.state.binders[*at + 1..] {
        binders.push(Binder {
            domain: join::substitute(&images, &binder.domain)?,
            ..binder.clone()
        });
        images = images.iter().map(|v| shift(v, 0)).collect::<Result<_>>()?;
        images.push(Term::Bound { index: 0 });
    }
    let mut next = point.clone();
    next.state.domains = binders.iter().map(|b| b.domain.clone()).collect();
    next.state.binders = binders;
    for local in next.state.locals.values_mut() {
        local.value = local
            .value
            .as_ref()
            .map(|v| join::substitute(&images, v))
            .transpose()?;
    }
    for value in next
        .state
        .models
        .values_mut()
        .chain(next.state.evidence.iter_mut().map(|(_, v)| v))
        .chain(next.state.entry_inputs.iter_mut().map(|(_, v)| v))
    {
        *value = join::substitute(&images, value)?;
    }
    next.goal = join::substitute(&images, &next.goal)?;
    check_point(env, &next)?;
    Ok(Specialized {
        point: next,
        images,
    })
}

#[derive(Clone, Debug)]
pub struct KeptBinding {
    pub id: u32,
    pub owner: u32,
    pub places: Vec<(String, Ty)>,
    pub family: Term,
}
#[derive(Clone, Debug)]
pub struct Context {
    pub point: Point,
    pub source: SourceContext,
    pub kept: Vec<KeptBinding>,
}
fn current_values(point: &Point, places: &[(String, Ty)]) -> Result<Vec<Term>> {
    places
        .iter()
        .map(|(name, ty)| {
            let local = point
                .state
                .locals
                .get(name)
                .ok_or("loop source: unknown kept place")?;
            if local.ty != *ty {
                return Err("loop source: kept place changed its runtime type".into());
            }
            if !local.readable {
                return Err("loop source: kept place is not readable".into());
            }
            local
                .value
                .clone()
                .ok_or_else(|| "loop source: kept place has no value".into())
        })
        .collect()
}
fn family_domains(
    env: &mut CheckedLogicEnv,
    point: &Point,
    places: &[(String, Ty)],
) -> Result<Vec<Term>> {
    let models = point.state.models.clone().into_iter().collect();
    places
        .iter()
        .enumerate()
        .map(|(i, (name, ty))| {
            let model = crate::runtime_model::captured(
                env,
                &point.state.domains,
                &models,
                ty,
                point.state.locals.get(name).and_then(|v| v.value.as_ref()),
            )?;
            shifts(&model, i)
        })
        .collect()
}
fn active_loops(point: &Point) -> Vec<(Vec<usize>, String)> {
    point
        .state
        .binders
        .iter()
        .filter_map(|b| match &b.origin {
            Origin::LoopPremise(label)
                if point.boundary.path.starts_with(&b.path)
                    && point.boundary.path.get(b.path.len()) == Some(&0) =>
            {
                Some((b.path.clone(), label.clone()))
            }
            _ => None,
        })
        .collect()
}
fn active_arms(point: &Point) -> Vec<Vec<usize>> {
    point
        .state
        .binders
        .iter()
        .filter_map(|b| {
            if matches!(b.origin, Origin::BranchGuard(_) | Origin::EnumGuard(_))
                && point.boundary.path.starts_with(&b.path)
                && point.boundary.path.len() > b.path.len()
            {
                Some(point.boundary.path[..b.path.len() + 1].to_vec())
            } else {
                None
            }
        })
        .collect()
}
fn forward(current: &Boundary, next: &Boundary) -> bool {
    let n = current
        .path
        .iter()
        .zip(&next.path)
        .take_while(|(a, b)| a == b)
        .count();
    match (current.path.get(n), next.path.get(n)) {
        (None, None) => current.phase == Phase::Before || next.phase == Phase::After,
        (None, Some(_)) => current.phase == Phase::Before,
        (Some(_), None) => next.phase == Phase::After,
        (Some(a), Some(b)) => a < b,
    }
}
fn shift_source(source: &SourceContext, amount: usize) -> Result<SourceContext> {
    let mut next = source.clone();
    for fact in &mut next.facts {
        fact.ty = shifts(&fact.ty, amount)?;
        fact.proof = shifts(&fact.proof, amount)?;
    }
    for rewrite in &mut next.rewrites {
        rewrite.model = shifts(&rewrite.model, amount)?;
        rewrite.left = shifts(&rewrite.left, amount)?;
        rewrite.right = shifts(&rewrite.right, amount)?;
        rewrite.proof = shifts(&rewrite.proof, amount)?;
    }
    Ok(next)
}
fn named(context: &Context, id: u32, owner: u32) -> Result<&Fact> {
    let mut matches = context
        .source
        .facts
        .iter()
        .filter(|f| f.origin == FactOrigin::Named(id) && f.owner == owner);
    let fact = matches
        .next()
        .ok_or("loop source: kept proof name is absent")?;
    if matches.next().is_some() {
        return Err("loop source: kept proof name is ambiguous".into());
    }
    Ok(fact)
}
impl Context {
    pub fn initial(env: &mut CheckedLogicEnv, point: Point) -> Result<Self> {
        if point.boundary
            != (Boundary {
                path: vec![],
                phase: Phase::Before,
            })
        {
            return Err("loop source: initial context is not the function-entry boundary".into());
        }
        if !point
            .state
            .binders
            .iter()
            .all(|b| matches!(b.origin, Origin::Entry(_)))
        {
            return Err("loop source: initial context contains non-entry premises".into());
        }
        check_point(env, &point)?;
        Ok(Self {
            point,
            source: SourceContext::default(),
            kept: vec![],
        })
    }
    pub fn event(&self, env: &mut CheckedLogicEnv, event: &EventKind) -> Result<Self> {
        let mut next = self.clone();
        next.source.event(env, &next.point.state, event)?;
        next.kept.retain(|b| next.source.scopes.contains(&b.owner));
        Ok(next)
    }
    pub fn advance(&self, env: &mut CheckedLogicEnv, next: Point) -> Result<Self> {
        if active_loops(&self.point) != active_loops(&next) {
            return Err("loop source: a loop exit requires a shared source exit context".into());
        }
        let arms = active_arms(&self.point);
        if !active_arms(&next).starts_with(&arms) {
            return Err(
                "loop source: leaving a branch requires a shared source continuation".into(),
            );
        }
        if !forward(&self.point.boundary, &next.boundary) {
            return Err("loop source: ordinary source advancement cannot follow a backward or sibling-arm edge".into());
        }
        if self.point.boundary == next.boundary
            && (self.point.state != next.state || self.point.goal != next.goal)
        {
            return Err("loop source: one source boundary changed its actual trace context".into());
        }
        if !next.state.binders.starts_with(&self.point.state.binders) {
            return Err("loop source: continuation changed its predecessor telescope".into());
        }
        let mut source = self.source.clone();
        let mut kept = self.kept.clone();
        let suffix = &next.state.binders[self.point.state.binders.len()..];
        for binder in suffix {
            if matches!(
                binder.origin,
                Origin::LoopInvariant(_) | Origin::LoopValue(_) | Origin::LoopPremise(_)
            ) {
                return Err("loop source: loop head needs explicit kept specialization".into());
            }
            if matches!(binder.origin, Origin::BranchGuard(_) | Origin::EnumGuard(_))
                && !(next.boundary.path.starts_with(&binder.path)
                    && next.boundary.path.len() > binder.path.len())
            {
                return Err(
                    "loop source: a completed conditional requires a shared source continuation"
                        .into(),
                );
            }
            source.intro(binder)?;
            for binding in &mut kept {
                binding.family = shift(&binding.family, 0)?;
            }
        }
        let expected = self
            .point
            .state
            .entry_inputs
            .iter()
            .map(|(name, v)| Ok((name.clone(), shifts(v, suffix.len())?)))
            .collect::<Result<Vec<_>>>()?;
        if next.state.entry_inputs != expected {
            return Err("loop source: continuation retargeted a frozen entry capture".into());
        }
        check_point(env, &next)?;
        Ok(Self {
            point: next,
            source,
            kept,
        })
    }
    pub fn declare_kept(
        &self,
        env: &mut CheckedLogicEnv,
        id: u32,
        names: &[String],
        family: Term,
        proof: Term,
    ) -> Result<Self> {
        if names.iter().collect::<BTreeSet<_>>().len() != names.len() {
            return Err("loop source: a kept template repeats a place".into());
        }
        if self.kept.iter().any(|b| b.id == id) {
            return Err("loop source: duplicate kept binding".into());
        }
        let places = names
            .iter()
            .map(|name| {
                self.point
                    .state
                    .locals
                    .get(name)
                    .map(|v| (name.clone(), v.ty.clone()))
                    .ok_or_else(|| "loop source: unknown kept place".into())
            })
            .collect::<Result<Vec<_>>>()?;
        let ty = closed(
            &family_domains(env, &self.point, &places)?,
            Term::Sort { level: 0 },
            false,
        );
        check_at(env, &self.point.state.domains, family.clone(), ty)?;
        let ty = applied(family.clone(), current_values(&self.point, &places)?);
        let mut next = self.event(env, &EventKind::BoundProof { id, ty, proof })?;
        next.kept.push(KeptBinding {
            id,
            owner: *next.source.scopes.last().unwrap_or(&0),
            places,
            family,
        });
        Ok(next)
    }
    pub fn assign_kept(&self, env: &mut CheckedLogicEnv, id: u32, proof: Term) -> Result<Self> {
        let binding = self
            .kept
            .iter()
            .find(|b| b.id == id)
            .ok_or("loop source: unknown kept binding")?;
        if !self.source.scopes.contains(&binding.owner) {
            return Err("loop source: kept binding is out of scope".into());
        }
        let ty = applied(
            binding.family.clone(),
            current_values(&self.point, &binding.places)?,
        );
        check_at(env, &self.point.state.domains, proof.clone(), ty.clone())?;
        named(self, id, binding.owner)?;
        let mut next = self.clone();
        for fact in &mut next.source.facts {
            if fact.origin == FactOrigin::Named(id) && fact.owner == binding.owner {
                fact.ty = ty.clone();
                fact.proof = proof.clone();
            }
        }
        Ok(next)
    }
}
pub struct HeadContext {
    pub context: Context,
    pub path: Vec<usize>,
    pub label: String,
    pub outer_telescope: Vec<Binder>,
    pub places: Vec<(String, Ty)>,
    pub kept: KeptInvariant,
    pub entry_proof: Term,
    pub obligations: InvariantGoals,
}
pub fn enter_head(
    env: &mut CheckedLogicEnv,
    entry: &Context,
    cutpoint: &Cutpoint,
    head: &Point,
    ids: &[u32],
) -> Result<HeadContext> {
    if entry.point.boundary
        != (Boundary {
            path: cutpoint.path.clone(),
            phase: Phase::Before,
        })
        || entry.point.state != cutpoint.state
    {
        return Err("loop source: invariant entry does not match its actual cutpoint".into());
    }
    if ids.iter().collect::<BTreeSet<_>>().len() != ids.len() {
        return Err("loop source: repeated loop kept binding".into());
    }
    let head_path = cutpoint.path.iter().copied().chain([0]).collect::<Vec<_>>();
    if head.boundary
        != (Boundary {
            path: head_path,
            phase: Phase::Before,
        })
    {
        return Err("loop source: requested point is not the actual loop body entry".into());
    }
    let expected = std::iter::once(Origin::LoopInvariant(cutpoint.label.clone()))
        .chain(
            cutpoint
                .carried
                .iter()
                .map(|(name, _)| Origin::LoopValue(name.clone())),
        )
        .chain([Origin::LoopPremise(cutpoint.label.clone())])
        .collect::<Vec<_>>();
    let offset = entry.point.state.binders.len();
    if !head.state.binders.starts_with(&entry.point.state.binders)
        || head.state.binders[offset..]
            .iter()
            .map(|b| &b.origin)
            .collect::<Vec<_>>()
            != expected.iter().collect::<Vec<_>>()
        || head.state.binders[offset..]
            .iter()
            .any(|b| b.path != cutpoint.path)
    {
        return Err("loop source: loop head has an unexpected binder identity or order".into());
    }
    let domains = family_domains(env, &entry.point, &cutpoint.carried)?;
    if cutpoint.invariant_type != closed(&domains, Term::Sort { level: 0 }, false) {
        return Err("loop source: invariant type does not match carried places".into());
    }
    let arity = cutpoint.carried.len();
    let mut templates = vec![];
    let mut entry_proofs = vec![];
    let mut owners = vec![];
    for id in ids {
        let binding = entry
            .kept
            .iter()
            .find(|b| b.id == *id)
            .ok_or("loop source: loop names an undeclared kept proof")?;
        let fact = named(entry, *id, binding.owner)?;
        let args = binding
            .places
            .iter()
            .map(|(name, ty)| {
                let value = current_values(&entry.point, &[(name.clone(), ty.clone())])?.remove(0);
                match cutpoint.carried.iter().position(|(n, _)| n == name) {
                    Some(i) => Ok(Term::Bound {
                        index: (arity - 1 - i) as u32,
                    }),
                    None => shifts(&value, arity),
                }
            })
            .collect::<Result<Vec<_>>>()?;
        templates.push(KeptTemplate {
            id: *id,
            family: closed(
                &domains,
                applied(shifts(&binding.family, arity)?, args),
                true,
            ),
        });
        entry_proofs.push(fact.proof.clone());
        owners.push((*id, binding.owner));
    }
    let ds = &entry.point.state.domains;
    let kept = KeptInvariant::new(env, ds, cutpoint.invariant_type.clone(), templates)?;
    let entry_proof = kept.establish(
        env,
        ds,
        &current_values(&entry.point, &cutpoint.carried)?,
        &entry_proofs,
    )?;
    let obligations = super::specialize(env, ds, &entry.point.goal, &kept.predicate)?;
    if obligations.r#type != cutpoint.invariant_type {
        return Err("loop source: entry goal describes another invariant".into());
    }
    let next = specialize(env, head, &cutpoint.path, &cutpoint.label, &kept.predicate)?.point;
    let head_goal = closed(&next.state.domains[offset..], next.goal.clone(), false);
    if head_goal != obligations.body {
        return Err("loop source: specialized head changed the actual body obligation".into());
    }
    let values = current_values(&next, &cutpoint.carried)?;
    let projected = kept.shifted(arity + 1)?.project(
        env,
        &next.state.domains,
        &values,
        Term::Bound { index: 0 },
    )?;
    let mut source = entry.source.clone();
    source
        .facts
        .retain(|f| !matches!(f.origin,FactOrigin::Named(id) if ids.contains(&id)));
    source = shift_source(&source, arity + 1)?;
    for (id, ty, proof) in projected {
        let owner = owners
            .iter()
            .find(|(n, _)| *n == id)
            .ok_or("loop source: projected proof lost its source owner")?
            .1;
        source.facts.push(Fact {
            origin: FactOrigin::Named(id),
            owner,
            ty,
            proof,
        });
    }
    let mut bindings = entry.kept.clone();
    for binding in &mut bindings {
        binding.family = shifts(&binding.family, arity + 1)?;
    }
    Ok(HeadContext {
        context: Context {
            point: next,
            source,
            kept: bindings,
        },
        path: cutpoint.path.clone(),
        label: cutpoint.label.clone(),
        outer_telescope: entry.point.state.binders.clone(),
        places: cutpoint.carried.clone(),
        kept,
        entry_proof,
        obligations,
    })
}
impl HeadContext {
    /// A backedge consumes the currently stored proof values, never substitute
    /// facts found by a new search after the source omitted an assignment.
    pub fn backedge(
        &self,
        env: &mut CheckedLogicEnv,
        context: &Context,
        raw: &Jump,
    ) -> Result<Term> {
        if raw.kind != JumpKind::Continue || raw.target_path != self.path || raw.label != self.label
        {
            return Err("loop source: backedge does not target this actual loop".into());
        }
        let point = Point {
            boundary: Boundary {
                path: raw.path.clone(),
                phase: Phase::Before,
            },
            state: raw.state.clone(),
            goal: raw.goal.clone(),
        };
        let selected =
            specialize(env, &point, &self.path, &self.label, &self.kept.predicate)?.point;
        if context.point.boundary != selected.boundary
            || context.point.state != selected.state
            || context.point.goal != selected.goal
        {
            return Err(
                "loop source: current kept arguments do not describe the actual backedge".into(),
            );
        }
        if !context
            .point
            .state
            .binders
            .starts_with(&self.outer_telescope)
        {
            return Err("loop source: backedge changed the invariant's outer captures".into());
        }
        let current = self
            .kept
            .shifted(context.point.state.binders.len() - self.outer_telescope.len())?;
        let values = current_values(&context.point, &self.places)?;
        let proofs = self
            .kept
            .templates
            .iter()
            .map(|t| {
                let binding = context
                    .kept
                    .iter()
                    .find(|b| b.id == t.id)
                    .ok_or("loop source: backedge kept binding is no longer visible")?;
                Ok(named(context, t.id, binding.owner)?.proof.clone())
            })
            .collect::<Result<Vec<_>>>()?;
        let proof = current.establish(env, &context.point.state.domains, &values, &proofs)?;
        check_at(
            env,
            &context.point.state.domains,
            proof.clone(),
            context.point.goal.clone(),
        )?;
        Ok(proof)
    }
}
