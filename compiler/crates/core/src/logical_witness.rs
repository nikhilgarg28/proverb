//! Logical trait evidence is checked even when the implementation is unused.
//! Explicit model telescopes preserve receiver and ordinary argument identity.
//! Generic witnesses quantify models and declared logical bounds before the interface.
//! Ordinary associated types are checked separately from the logical interface.
//! Indexed families and associated equalities remain representation gaps.
use crate::TypeParameter;
use crate::generics::environment::{
    Environment, Evidence as SelectedEvidence, Scope as GenericScope,
};
use crate::{
    Program, TraitApplication, TraitDecl, Ty,
    proof_kernel::{CheckedLogicEnv, Term},
};
use std::collections::{HashMap, HashSet};
fn model(ty: &Ty) -> Result<Term> {
    crate::runtime_model::model_type(None, &Models::new(), ty)
}
/// Apply exactly the models named by the declaration's telescope. The result
/// is an unchecked candidate type; callers still admit it through the kernel.
pub fn instantiated(t: &TraitDecl, a: &TraitApplication, interface: &Term) -> Result<Term> {
    instantiated_with(None, t, a, interface, model)
}
pub(crate) fn instantiated_with(
    program: Option<&Program>,
    t: &TraitDecl,
    a: &TraitApplication,
    interface: &Term,
    model: impl FnMut(&Ty) -> Result<Term>,
) -> Result<Term> {
    instantiated_with_snapshot(t, a, interface, model, |ty| {
        crate::runtime_model::snapshot_type(program, ty)
    })
}

fn instantiated_with_snapshot(
    t: &TraitDecl,
    a: &TraitApplication,
    interface: &Term,
    mut model: impl FnMut(&Ty) -> Result<Term>,
    snapshot: impl FnOnce(&Ty) -> Result<Term>,
) -> Result<Term> {
    if t.parameters.len() != a.types.len() {
        return Err("wrong logical interface type argument count".into());
    }
    let family =
        t.logical_models
            .iter()
            .try_fold(interface.clone(), |family, name| -> Result<Term> {
                let ty = if name == "Self" {
                    &a.receiver
                } else {
                    let at = t
                        .parameters
                        .iter()
                        .position(|p| &p.name == name)
                        .ok_or("unknown logical interface model parameter")?;
                    &a.types[at]
                };
                Ok(Term::App {
                    r#fn: Box::new(family),
                    arg: Box::new(model(ty)?),
                })
            })?;
    Ok(if t.logical_self_snapshot {
        app(family, snapshot(&a.receiver)?)
    } else {
        family
    })
}

type Result<T> = std::result::Result<T, String>;
pub(crate) type Models = HashMap<String, Term>;
pub(crate) type Evidence = Vec<(TraitApplication, Term)>;
fn app(f: Term, arg: Term) -> Term {
    Term::App {
        r#fn: Box::new(f),
        arg: Box::new(arg),
    }
}
fn pi(domain: Term, body: Term) -> Term {
    Term::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}

fn shift(term: &Term, depth: u32) -> Result<Term> {
    Ok(match term {
        Term::Bound { index } if *index >= depth => Term::Bound {
            index: index
                .checked_add(1)
                .ok_or("logical witness binder overflow")?,
        },
        Term::App { r#fn, arg } => app(shift(r#fn, depth)?, shift(arg, depth)?),
        Term::Pi { domain, body } => pi(shift(domain, depth)?, shift(body, depth + 1)?),
        Term::Lam { domain, body } => Term::Lam {
            domain: Box::new(shift(domain, depth)?),
            body: Box::new(shift(body, depth + 1)?),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(shift(r#type, depth)?),
            value: Box::new(shift(value, depth)?),
            body: Box::new(shift(body, depth + 1)?),
        },
        _ => term.clone(),
    })
}
fn mentions_snapshot_parameter(ty: &Ty, name: &str) -> bool {
    match ty {
        Ty::Param(parameter) => parameter == name,
        Ty::Apply(_, arguments, _) => arguments
            .iter()
            .any(|ty| mentions_snapshot_parameter(ty, name)),
        _ => false,
    }
}

fn snapshot_bound_receivers<'a>(
    traits: &[TraitDecl],
    bounds: &'a [TraitApplication],
) -> Vec<&'a Ty> {
    bounds
        .iter()
        .filter(|bound| {
            traits
                .iter()
                .any(|trait_| trait_.name == bound.name && trait_.logical_self_snapshot)
        })
        .map(|bound| &bound.receiver)
        .collect()
}

pub fn bound_snapshot_parameters<'a>(
    traits: &[TraitDecl],
    parameters: &'a [TypeParameter],
    bounds: &[TraitApplication],
) -> Vec<&'a TypeParameter> {
    snapshot_parameters(traits, parameters, bounds, &[])
}

fn snapshot_parameters<'a>(
    traits: &[TraitDecl],
    parameters: &'a [TypeParameter],
    bounds: &[TraitApplication],
    requested: &[&Ty],
) -> Vec<&'a TypeParameter> {
    if parameters.is_empty() {
        return vec![];
    }
    let receivers = snapshot_bound_receivers(traits, bounds);
    parameters
        .iter()
        .filter(|parameter| {
            receivers
                .iter()
                .chain(requested)
                .any(|ty| mentions_snapshot_parameter(ty, &parameter.name))
        })
        .collect()
}

pub fn implementation_snapshot_parameters<'a>(
    program: &Program,
    declaration: &TraitDecl,
    implementation: &'a crate::ImplDecl,
) -> Vec<&'a TypeParameter> {
    let mut receivers = snapshot_bound_receivers(&program.generics.traits, &implementation.bounds);
    if declaration.logical_self_snapshot {
        receivers.push(&implementation.application.receiver);
    }
    implementation
        .parameters
        .iter()
        .filter(|parameter| {
            receivers
                .iter()
                .any(|ty| mentions_snapshot_parameter(ty, &parameter.name))
        })
        .collect()
}

/// Shared ABI for witness validation, source construction and runtime contracts.
/// Bounds are deduplicated in the declaration, never after substitution.
pub struct Scope {
    pub models: Models,
    pub snapshots: Models,
    pub evidence: Evidence,
    pub domains: Vec<Term>,
}
impl Scope {
    pub fn new(
        traits: &[TraitDecl],
        parameters: &[TypeParameter],
        bounds: &[TraitApplication],
    ) -> Result<Self> {
        Self::new_in(traits, parameters, bounds, None, &[])
    }
    pub(crate) fn new_in(
        traits: &[TraitDecl],
        parameters: &[TypeParameter],
        bounds: &[TraitApplication],
        program: Option<&Program>,
        requested_snapshots: &[&Ty],
    ) -> Result<Self> {
        Self::with_snapshot_parameters(
            traits,
            parameters,
            bounds,
            program,
            &snapshot_parameters(traits, parameters, bounds, requested_snapshots),
        )
    }

    fn with_snapshot_parameters(
        traits: &[TraitDecl],
        parameters: &[TypeParameter],
        bounds: &[TraitApplication],
        program: Option<&Program>,
        snapshot_parameters: &[&TypeParameter],
    ) -> Result<Self> {
        let input_count = parameters.len() + snapshot_parameters.len();
        let mut models = Models::new();
        for (i, p) in parameters.iter().enumerate() {
            let index = u32::try_from(input_count - 1 - i)
                .map_err(|_| "too many logical model parameters")?;
            if models
                .insert(p.name.clone(), Term::Bound { index })
                .is_some()
            {
                return Err("duplicate logical witness model parameter".into());
            }
        }
        let snapshots = snapshot_parameters
            .iter()
            .enumerate()
            .map(|(i, parameter)| {
                let index = u32::try_from(snapshot_parameters.len() - 1 - i)
                    .map_err(|_| "too many logical snapshot parameters")?;
                Ok((parameter.name.clone(), Term::Bound { index }))
            })
            .collect::<Result<Models>>()?;
        let mut scope = Self {
            models,
            snapshots,
            evidence: vec![],
            domains: vec![Term::Sort { level: 1 }; input_count],
        };
        for bound in bounds {
            if scope.evidence.iter().any(|(a, _)| a == bound) {
                continue;
            }
            let Some(declaration) = traits.iter().find(|t| t.name == bound.name) else {
                continue;
            };
            let Some(interface) = &declaration.logical_interface else {
                continue;
            };
            let domain = instantiated_with_snapshot(
                declaration,
                bound,
                interface,
                |ty| crate::runtime_model::model_type(program, &scope.models, ty),
                |ty| crate::runtime_model::snapshot_type_in(program, &scope.snapshots, ty),
            )?;
            scope.domains.push(domain);
            for term in scope.models.values_mut() {
                *term = shift(term, 0)?;
            }
            for term in scope.snapshots.values_mut() {
                *term = shift(term, 0)?;
            }
            for (_, term) in &mut scope.evidence {
                *term = shift(term, 0)?;
            }
            scope
                .evidence
                .push((bound.clone(), Term::Bound { index: 0 }));
        }
        Ok(scope)
    }
    pub fn close(&self, term: Term, lambda: bool) -> Term {
        self.domains.iter().rev().fold(term, |body, domain| {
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
}

/// Recursive queries may run during source proof production, before ordinary
/// core admission. Validate static coherence/termination before entering them.
fn validate_queries(p: &Program) -> Result<()> {
    crate::generics::matching::check_coherence(&p.generics.impls)?;
    crate::generics::termination::check(p)
}
#[derive(Clone)]
enum WitnessRef {
    Outer(Term),
    Node(usize),
}
struct WitnessNode {
    ty: Term,
    value: Term,
}
fn shifted_by(term: &Term, count: usize) -> Result<Term> {
    (0..count).try_fold(term.clone(), |t, _| shift(&t, 0))
}
impl WitnessRef {
    fn at(&self, depth: usize) -> Result<Term> {
        match self {
            Self::Outer(t) => shifted_by(t, depth),
            Self::Node(i) => Ok(Term::Bound {
                index: u32::try_from(
                    depth
                        .checked_sub(1 + i)
                        .ok_or("forward logical witness reference")?,
                )
                .map_err(|_| "logical witness binder overflow")?,
            }),
        }
    }
}
pub(crate) fn selected(
    p: &Program,
    context: &GenericScope,
    models: &Models,
    snapshots: &Models,
    evidence: &Evidence,
    application: &TraitApplication,
) -> Result<Term> {
    validate_queries(p)?;
    struct Builder<'a, 'p> {
        environment: Environment<'p>,
        context: &'a GenericScope,
        models: &'a Models,
        snapshots: &'a Models,
        evidence: &'a Evidence,
        nodes: Vec<WitnessNode>,
        memo: Vec<(TraitApplication, WitnessRef)>,
        active: Vec<TraitApplication>,
    }
    impl Builder<'_, '_> {
        fn resolve(&mut self, application: &TraitApplication) -> Result<WitnessRef> {
            if let Some((_, value)) = self.evidence.iter().find(|(a, _)| a == application) {
                return Ok(WitnessRef::Outer(value.clone()));
            }
            if let Some((_, value)) = self.memo.iter().find(|(a, _)| a == application) {
                return Ok(value.clone());
            }
            if self.active.contains(application) {
                return Err("cyclic logical witness selection".into());
            }
            let SelectedEvidence::Implementation(d, m) =
                self.environment.evidence(self.context, application)?
            else {
                return Err("this logical bound has no represented evidence path".into());
            };
            if !d.indices.is_empty() || !d.equalities.is_empty() {
                return Err("logical implementation witnesses with indices or associated equalities are not represented yet".into());
            }
            let witness = d
                .logical_witness
                .clone()
                .ok_or("implementation has no logical witness")?;
            self.active.push(application.clone());
            let mut seen = vec![];
            let mut arguments = vec![];
            for bound in &d.bounds {
                if seen.contains(&bound) {
                    continue;
                }
                seen.push(bound);
                if !self
                    .environment
                    .program
                    .generics
                    .traits
                    .iter()
                    .any(|t| t.name == bound.name && t.logical_interface.is_some())
                {
                    continue;
                }
                arguments.push(self.resolve(&m.substitution.application(bound))?);
            }
            if d.parameters.is_empty() && arguments.is_empty() {
                self.active.pop();
                return Ok(WitnessRef::Outer(witness));
            }
            let mut term = witness;
            for parameter in &d.parameters {
                let ty = m
                    .substitution
                    .types
                    .get(&parameter.name)
                    .ok_or("undetermined logical witness model parameter")?;
                term = app(
                    term,
                    shifted_by(
                        &crate::runtime_model::model_type(
                            Some(self.environment.program),
                            self.models,
                            ty,
                        )?,
                        self.nodes.len(),
                    )?,
                );
            }
            let tr = self
                .environment
                .program
                .generics
                .traits
                .iter()
                .find(|t| t.name == application.name)
                .ok_or("unknown logical witness trait")?;
            for parameter in implementation_snapshot_parameters(self.environment.program, tr, d) {
                let ty = m
                    .substitution
                    .types
                    .get(&parameter.name)
                    .ok_or("undetermined logical witness snapshot parameter")?;
                let snapshot = crate::runtime_model::snapshot_type_in(
                    Some(self.environment.program),
                    self.snapshots,
                    ty,
                )?;
                term = app(term, shifted_by(&snapshot, self.nodes.len())?);
            }
            for argument in &arguments {
                term = app(term, argument.at(self.nodes.len())?);
            }
            self.active.pop();
            let interface = tr
                .logical_interface
                .as_ref()
                .ok_or("logical witness has no interface")?;
            let ty = instantiated_with_snapshot(
                tr,
                application,
                interface,
                |ty| {
                    shifted_by(
                        &crate::runtime_model::model_type(
                            Some(self.environment.program),
                            self.models,
                            ty,
                        )?,
                        self.nodes.len(),
                    )
                },
                |ty| {
                    shifted_by(
                        &crate::runtime_model::snapshot_type_in(
                            Some(self.environment.program),
                            self.snapshots,
                            ty,
                        )?,
                        self.nodes.len(),
                    )
                },
            )?;
            let value = WitnessRef::Node(self.nodes.len());
            self.nodes.push(WitnessNode { ty, value: term });
            self.memo.push((application.clone(), value.clone()));
            Ok(value)
        }
    }
    let mut builder = Builder {
        environment: Environment::new(p),
        context,
        models,
        snapshots,
        evidence,
        nodes: vec![],
        memo: vec![],
        active: vec![],
    };
    let result = builder.resolve(application)?.at(builder.nodes.len())?;
    Ok(builder
        .nodes
        .into_iter()
        .rev()
        .fold(result, |body, node| Term::LetE {
            r#type: Box::new(node.ty),
            value: Box::new(node.value),
            body: Box::new(body),
        }))
}

/// The complete unchecked candidate type of an implementation's witness.
/// Used by independent admission and by actual-kernel comparison requests.
pub fn implementation_type(p: &Program, d: &crate::ImplDecl) -> Result<Term> {
    if !d.indices.is_empty() || !d.equalities.is_empty() {
        return Err(
            "logical implementation witnesses with indices or associated equalities are not represented yet".into(),
        );
    }
    let declaration = p
        .generics
        .traits
        .iter()
        .find(|t| t.name == d.application.name)
        .ok_or("unknown logical implementation trait")?;
    let interface = declaration
        .logical_interface
        .as_ref()
        .ok_or("no logical implementation interface")?;
    let snapshot_parameters = implementation_snapshot_parameters(p, declaration, d);
    let scope = Scope::with_snapshot_parameters(
        &p.generics.traits,
        &d.parameters,
        &d.bounds,
        Some(p),
        &snapshot_parameters,
    )?;
    let result = instantiated_with_snapshot(
        declaration,
        &d.application,
        interface,
        |ty| crate::runtime_model::model_type(Some(p), &scope.models, ty),
        |ty| crate::runtime_model::snapshot_type_in(Some(p), &scope.snapshots, ty),
    )?;
    Ok(scope.close(result, false))
}

/// Check the interface and return its checked family type for a kernel comparison.
pub fn checked_interface_type(
    env: &mut CheckedLogicEnv,
    t: &TraitDecl,
    interface: &Term,
) -> Result<Term> {
    let arity = t.logical_models.len() + usize::from(t.logical_self_snapshot);
    let family_type = |level| {
        (0..arity).fold(Term::Sort { level }, |body, _| {
            pi(Term::Sort { level: 1 }, body)
        })
    };
    // Type-valued fields raise the witness universe. The inputs remain Types.
    let regular = family_type(1);
    match env.check(interface.clone(), regular.clone()) {
        Ok(_) => Ok(regular),
        Err(error) => {
            let dependent = family_type(2);
            env.check(interface.clone(), dependent.clone())
                .map_err(|_| error)?;
            Ok(dependent)
        }
    }
}

pub(crate) fn check(env: &mut CheckedLogicEnv, p: &Program) -> Result<()> {
    for t in &p.generics.traits {
        if (!t.logical_models.is_empty() || t.logical_self_snapshot)
            && t.logical_interface.is_none()
        {
            return Err("logical model binders require a declared interface".into());
        }
        if let Some(interface) = &t.logical_interface {
            if !t.indices.is_empty()
                || !t.bounds.is_empty()
                || t.associated.iter().any(|a| !a.indices.is_empty())
            {
                return Err(
                    "logical interface families with indices or trait bounds are not represented yet"
                        .into(),
                );
            }
            let mut seen = HashSet::new();
            if t.logical_models.iter().any(|n| {
                !seen.insert(n) || (n != "Self" && !t.parameters.iter().any(|p| &p.name == n))
            }) {
                return Err(
                    "logical interface model binders must name distinct declared parameters".into(),
                );
            }
            checked_interface_type(env, t, interface)?;
        }
    }
    for d in &p.generics.impls {
        let t = p
            .generics
            .traits
            .iter()
            .find(|t| t.name == d.application.name)
            .ok_or("unknown trait for logical implementation witness")?;
        match (&t.logical_interface, &d.logical_witness) {
            (None, None) => {}
            (Some(_), None) => {
                return Err("implementation is missing the trait's logical witness".into());
            }
            (None, Some(_)) => {
                return Err("implementation has no declared logical interface".into());
            }
            (Some(_), Some(witness)) => {
                env.check(witness.clone(), implementation_type(p, d)?)?;
            }
        }
    }
    Ok(())
}
