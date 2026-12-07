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
    mut model: impl FnMut(&Ty) -> Result<Term>,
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
        app(
            family,
            crate::runtime_model::snapshot_type(program, &a.receiver)?,
        )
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

/// Shared ABI for witness validation, source construction and runtime contracts.
/// Bounds are deduplicated in the declaration, never after substitution.
pub struct Scope {
    pub models: Models,
    pub evidence: Evidence,
    pub domains: Vec<Term>,
}
impl Scope {
    pub fn new(
        traits: &[TraitDecl],
        parameters: &[TypeParameter],
        bounds: &[TraitApplication],
    ) -> Result<Self> {
        Self::new_in(traits, parameters, bounds, None)
    }
    pub(crate) fn new_in(
        traits: &[TraitDecl],
        parameters: &[TypeParameter],
        bounds: &[TraitApplication],
        program: Option<&Program>,
    ) -> Result<Self> {
        let mut models = Models::new();
        for (i, p) in parameters.iter().enumerate() {
            let index = u32::try_from(parameters.len() - 1 - i)
                .map_err(|_| "too many logical model parameters")?;
            if models
                .insert(p.name.clone(), Term::Bound { index })
                .is_some()
            {
                return Err("duplicate logical witness model parameter".into());
            }
        }
        let mut scope = Self {
            models,
            evidence: vec![],
            domains: vec![Term::Sort { level: 1 }; parameters.len()],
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
            let domain = instantiated_with(program, declaration, bound, interface, |ty| {
                crate::runtime_model::model_type(program, &scope.models, ty)
            })?;
            scope.domains.push(domain);
            for term in scope.models.values_mut() {
                *term = crate::runtime_model::shift(term, 1, 0)?;
            }
            for (_, term) in &mut scope.evidence {
                *term = crate::runtime_model::shift(term, 1, 0)?;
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
pub(crate) fn shifted_by(term: &Term, count: usize) -> Result<Term> {
    if count == 0 {
        return Ok(term.clone());
    }
    let count = u32::try_from(count).map_err(|_| "logical witness binder overflow")?;
    crate::runtime_model::shift(term, count, 0)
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
    evidence: &Evidence,
    application: &TraitApplication,
) -> Result<Term> {
    validate_queries(p)?;
    struct Builder<'a, 'p> {
        environment: Environment<'p>,
        context: &'a GenericScope,
        models: &'a Models,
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
            let mut term = witness.clone();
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
            for argument in &arguments {
                term = app(term, argument.at(self.nodes.len())?);
            }
            self.active.pop();
            if d.parameters.is_empty() && arguments.is_empty() {
                return Ok(WitnessRef::Outer(witness));
            }
            let tr = self
                .environment
                .program
                .generics
                .traits
                .iter()
                .find(|t| t.name == application.name)
                .ok_or("unknown logical witness trait")?;
            let interface = tr
                .logical_interface
                .as_ref()
                .ok_or("logical witness has no interface")?;
            let ty = instantiated_with(
                Some(self.environment.program),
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

fn resource_scope(
    program: &Program,
    context: &GenericScope,
    locals: &[Term],
    carrier: &Ty,
) -> Result<(Vec<Term>, Term, Term)> {
    let mut resources = program.generics.traits.iter().filter(|t| t.resource);
    let resource = resources
        .next()
        .ok_or("token steps require one Resource interface")?;
    if resources.next().is_some() {
        return Err("token steps require one Resource interface".into());
    }
    let mut binders = Scope::new_in(
        &program.generics.traits,
        &context.parameters,
        &context.bounds,
        Some(program),
    )?;
    for model in binders.models.values_mut() {
        *model = shifted_by(model, locals.len())?;
    }
    for (_, term) in &mut binders.evidence {
        *term = shifted_by(term, locals.len())?;
    }
    let model = crate::runtime_model::model_type(Some(program), &binders.models, carrier)?;
    let application = TraitApplication {
        name: resource.name.clone(),
        receiver: carrier.clone(),
        types: Vec::new(),
        indices: Vec::new(),
    };
    let witness = selected(
        program,
        context,
        &binders.models,
        &binders.evidence,
        &application,
    )?;
    binders.domains.extend_from_slice(locals);
    Ok((binders.domains, model, witness))
}

/// The exact proposition for Create's typed input. Its predicate comes from
/// the selected Resource witness for `carrier`. The resulting telescope and
/// proposition must be checked with the supplied proof before a step is admitted.
pub fn create_requirement(
    program: &Program,
    context: &GenericScope,
    locals: &[Term],
    carrier: &Ty,
    value: &Term,
) -> Result<(Vec<Term>, Term)> {
    let (domains, model, witness) = resource_scope(program, context, locals, carrier)?;
    let required = [model, witness, value.clone()]
        .into_iter()
        .fold(crate::proof_kernel::resource_validity(), app);
    Ok((domains, required))
}

pub(crate) fn joined_contribution(
    program: &Program,
    scope: &GenericScope,
    locals: &[Term],
    carrier: &Ty,
    left: Term,
    right: Term,
) -> Result<(Vec<Term>, Term, Term)> {
    let (domains, model, witness) = resource_scope(program, scope, locals, carrier)?;
    let joined = [model.clone(), witness, left, right]
        .into_iter()
        .fold(crate::proof_kernel::resource_join(), app);
    Ok((domains, model, joined))
}

fn with_resource_witness(model: Term, witness: Term, body: Term) -> Term {
    Term::LetE {
        r#type: Box::new(app(crate::proof_kernel::resource_interface(), model)),
        value: Box::new(witness),
        body: Box::new(body),
    }
}

pub(crate) fn update_requirement(
    program: &Program,
    scope: &GenericScope,
    locals: &[Term],
    carrier: &Ty,
    old: &Term,
    new: &Term,
) -> Result<(Vec<Term>, Term)> {
    let (domains, model, witness) = resource_scope(program, scope, locals, carrier)?;
    // In the frame body, index 1 is the let-bound witness and index 0
    // is the arbitrary frame. Both sides use this same witness binding.
    let framed_model = shifted_by(&model, 2)?;
    let framed_witness = Term::Bound { index: 1 };
    let join = app(
        app(crate::proof_kernel::resource_join(), framed_model.clone()),
        framed_witness.clone(),
    );
    let valid = app(
        app(crate::proof_kernel::resource_validity(), framed_model),
        framed_witness,
    );
    let framed = |value: &Term| -> Result<Term> {
        let sum = app(
            app(join.clone(), shifted_by(value, 2)?),
            Term::Bound { index: 0 },
        );
        Ok(app(valid.clone(), sum))
    };
    let required = pi(
        shifted_by(&model, 1)?,
        pi(framed(old)?, shifted_by(&framed(new)?, 1)?),
    );
    Ok((domains, with_resource_witness(model, witness, required)))
}

pub(crate) fn borrowed_validation(
    program: &Program,
    scope: &GenericScope,
    locals: &[Term],
    carrier: &Ty,
    left: Term,
    right: Term,
) -> Result<(Vec<Term>, Term, Term)> {
    let (domains, model, witness) = resource_scope(program, scope, locals, carrier)?;
    let equality = [model.clone(), left.clone(), right.clone()]
        .into_iter()
        .fold(
            Term::Constant {
                name: "Eq".into(),
                levels: vec![1],
            },
            app,
        );
    let distinct = pi(
        equality,
        Term::Constant {
            name: "False".into(),
            levels: vec![],
        },
    );
    let bound_model = shifted_by(&model, 1)?;
    let bound_witness = Term::Bound { index: 0 };
    let joined = [
        bound_model.clone(),
        bound_witness.clone(),
        shifted_by(&left, 1)?,
        shifted_by(&right, 1)?,
    ]
    .into_iter()
    .fold(crate::proof_kernel::resource_join(), app);
    let conclusion = [bound_model, bound_witness, joined]
        .into_iter()
        .fold(crate::proof_kernel::resource_validity(), app);
    Ok((
        domains,
        distinct,
        with_resource_witness(model, witness, conclusion),
    ))
}

/// Check only Create's logical operands. Freshness and ownership are
/// obligations of the step that uses this judgement.
pub fn check_create_inputs(
    env: &mut CheckedLogicEnv,
    program: &Program,
    context: &GenericScope,
    locals: &[Term],
    carrier: &Ty,
    value: &Term,
    validity: &Term,
) -> Result<()> {
    let (domains, required) = create_requirement(program, context, locals, carrier, value)?;
    env.check_in_context(&domains, validity, &required)
}

/// Create's input telescope, required proof type and fresh location's type.
/// Elaboration uses these types to check the supplied source terms before
/// emitting a step. Core independently checks the step and handles freshness.
pub fn create_result_types(
    program: &Program,
    context: &GenericScope,
    locals: &[Term],
    carrier: &Ty,
    value: &Term,
) -> Result<(Vec<Term>, Term, Term)> {
    let (domains, model, witness) = resource_scope(program, context, locals, carrier)?;
    let location =
        location_type(program, &model).map_err(|_| "Create needs a checked Loc family")?;
    let required = [model, witness, value.clone()]
        .into_iter()
        .fold(crate::proof_kernel::resource_validity(), app);
    Ok((domains, required, location))
}

pub(crate) fn check_create_result(
    env: &mut CheckedLogicEnv,
    program: &Program,
    context: &GenericScope,
    locals: &[Term],
    carrier: &Ty,
    value: &Term,
    validity: &Term,
) -> Result<Term> {
    let (domains, required, location) =
        create_result_types(program, context, locals, carrier, value)?;
    env.check_in_context(&domains, validity, &required)?;
    Ok(location)
}

fn location_type(program: &Program, model: &Term) -> Result<Term> {
    let name = program
        .generics
        .traits
        .iter()
        .find(|t| t.resource)
        .and_then(|t| t.resource_location.as_ref())
        .ok_or("a token needs a checked Loc family")?;
    Ok(app(
        Term::Constant {
            name: name.clone(),
            levels: vec![],
        },
        model.clone(),
    ))
}

pub(crate) fn token_domains(
    program: &Program,
    scope: &GenericScope,
    locals: &[Term],
    carrier: &Ty,
) -> Result<(Vec<Term>, Term, Term)> {
    let (domains, model, _) = resource_scope(program, scope, locals, carrier)?;
    let location = location_type(program, &model)?;
    Ok((domains, model, location))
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
    let scope = Scope::new_in(&p.generics.traits, &d.parameters, &d.bounds, Some(p))?;
    let result = instantiated_with(Some(p), declaration, &d.application, interface, |ty| {
        crate::runtime_model::model_type(Some(p), &scope.models, ty)
    })?;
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

fn check_resource_interface(env: &mut CheckedLogicEnv, p: &Program, t: &TraitDecl) -> Result<()> {
    if t.logical_models != ["Self"]
        || t.logical_self_snapshot
        || !t.parameters.is_empty()
        || !t.indices.is_empty()
        || !t.bounds.is_empty()
        || !t.associated.is_empty()
        || !t.members.is_empty()
    {
        return Err("invalid Resource interface declaration".into());
    }
    let actual = t
        .logical_interface
        .as_ref()
        .ok_or("Resource declaration has no logical interface")?;
    let expected = crate::proof_kernel::resource_interface();
    let family = pi(Term::Sort { level: 1 }, Term::Sort { level: 1 });
    if let Some(name) = &t.resource_location {
        let definition = p
            .logical_definitions
            .iter()
            .find(|definition| &definition.name == name)
            .ok_or("missing definition of the Resource location family")?;
        let infinite = matches!(&definition.value, Term::Lam { domain, body }
            if **domain == (Term::Sort {level: 1})
                && matches!(body.as_ref(), Term::Constant {name, levels}
                    if matches!(name.as_str(), "Nat" | "Int") && levels.is_empty()));
        if !definition.opaque_body || definition.r#type != family || !infinite {
            return Err("invalid opaque Resource location family".into());
        }
    }
    let constant = |name: &str| Term::Constant {
        name: name.into(),
        levels: vec![2],
    };
    let term = app(app(constant("Eq.refl"), family.clone()), expected.clone());
    let ty = app(app(app(constant("Eq"), family), expected), actual.clone());
    env.check(term, ty)
        .map_err(|_| "Resource interface must declare join, valid, empty and their checked laws")?;
    Ok(())
}

pub(crate) fn check(env: &mut CheckedLogicEnv, p: &Program) -> Result<()> {
    let mut resource_seen = false;
    for t in &p.generics.traits {
        if t.resource {
            if resource_seen {
                return Err("more than one Resource interface declaration".into());
            }
            resource_seen = true;
            check_resource_interface(env, p, t)?;
            continue;
        }
        if t.resource_location.is_some() {
            return Err("only the Resource interface can designate its location family".into());
        }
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

#[cfg(test)]
mod resource_tests {
    use super::*;

    #[test]
    fn create_checks_the_contribution_in_its_dependent_context() {
        let mut program: Program = serde_json::from_str(
            r#"{"structs":[],"enums":[],"perms":[],"fns":[],"generics":{"traits":[
                  {"name":"Resource","resource":true,"logical_models":["Self"]}
                ]}}"#,
        )
        .unwrap();
        program.generics.traits[0].logical_interface =
            Some(crate::proof_kernel::resource_interface());
        let carrier = Ty::Param("R".into());
        let mut scope = GenericScope {
            parameters: vec![TypeParameter {
                name: "R".into(),
                discard: false,
                copy: false,
            }],
            bounds: vec![TraitApplication {
                name: "Resource".into(),
                receiver: carrier.clone(),
                types: vec![],
                indices: vec![],
            }],
            ..Default::default()
        };
        let bound = |index| Term::Bound { index };
        // The initial telescope is [R, witness, a, b].
        let mut locals = vec![bound(1), bound(2)];
        let (_, valid_a) =
            create_requirement(&program, &scope, &locals, &carrier, &bound(1)).unwrap();
        locals.push(valid_a);
        // Under the new proof binder, a and b are indices 2 and 1.
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        check_create_inputs(
            &mut env,
            &program,
            &scope,
            &locals,
            &carrier,
            &bound(2),
            &bound(0),
        )
        .unwrap();
        let stale = check_create_inputs(
            &mut env,
            &program,
            &scope,
            &locals,
            &carrier,
            &bound(1),
            &bound(0),
        );
        assert_eq!(stale.unwrap_err(), "inferred and claimed types differ");

        scope.bounds.clear();
        assert!(create_requirement(&program, &scope, &[], &carrier, &bound(0)).is_err());
    }
}
