//! Admission of erased resource steps. A runtime call cannot be made
//! invisible to execution by placing it in a Step statement.
use crate::{
    CallTarget, GenericFnDecl, Linkage, Mode, Operand, Program, Stmt, Ty,
    generics::{
        calls::member_scope,
        declarations::{impl_scope, trait_scope},
        environment::{Environment, Evidence, Scope},
    },
    intern::FxMap,
};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Step<'a> {
    Free(&'a str),
    Default(&'a str, &'a str),
    Implementation(&'a str, &'a str),
}

impl<'a> Step<'a> {
    fn name(self) -> &'a str {
        match self {
            Self::Free(name) | Self::Default(_, name) | Self::Implementation(_, name) => name,
        }
    }
}

enum Dependency<'a> {
    Body(Step<'a>),
    Member(&'a CallTarget),
}

struct Requests<'a> {
    dependencies: Vec<Dependency<'a>>,
    scope: Option<Box<Scope>>,
}

impl<'a> Requests<'a> {
    fn new(dependencies: Vec<Dependency<'a>>, scope: impl FnOnce() -> Scope) -> Self {
        let scope = dependencies
            .iter()
            .any(|edge| matches!(edge, Dependency::Member(_)))
            .then(|| Box::new(scope()));
        Self {
            dependencies,
            scope,
        }
    }
}

pub(crate) fn check(program: &Program) -> Result<(), String> {
    let has_resource = program.generics.traits.iter().any(|t| t.resource);
    let functions = program.fns.iter().map(|f| (f, None)).chain(
        program
            .generics
            .functions
            .iter()
            .map(|g| (&g.definition, Some(g))),
    );
    let mut requests = FxMap::default();
    for (f, generic) in functions {
        let admitted = (f.body.is_some() && f.trusted.is_none())
            || (f.resource_step && f.body.is_none() && f.trusted.is_some());
        if let Some(signature) = &f.token_contract {
            // An indexed proof requirement can use the logical telescope even
            // when the callee transfers no permission or logical result.
            let indexed_inputs = !signature.index_inputs.is_empty()
                && signature.index_inputs.len() < signature.domains.len();
            if !admitted
                || !signature.index_inputs.is_empty()
                    && (generic.is_none()
                        || (!f.resource_step && !signature.has_record_ports() && !indexed_inputs))
                || !has_resource
                || !f.needs.is_empty()
                || !f.gives.is_empty()
                || !f.needs_p.is_empty()
                || !f.gives_p.is_empty()
                || f.lparams != signature.index_inputs
                || !f.lresults.is_empty()
                || (signature.needs.is_empty()
                    && !signature.has_record_ports()
                    && signature.results.is_empty()
                    && signature.gives.is_empty()
                    && !indexed_inputs)
            {
                return Err(format!("{}: invalid typed token signature", f.name));
            }
        }
        if !f.resource_step {
            if f.token_contract.is_some()
                && (f.name == "main"
                    || f.linkage != Linkage::Internal
                    || f.ret_mode != Mode::Val
                    || f.intrinsic.is_some()
                    || program.is_enter(&f.name)
                    || program.is_exit(&f.name))
            {
                return Err(format!("{}: unsupported runtime token signature", f.name));
            }
            continue;
        }
        if !f.params.is_empty()
            || f.ret != Ty::Unit
            || f.ret_mode != Mode::Val
            || f.linkage != Linkage::Internal
            || f.intrinsic.is_some()
            || f.typed_postcondition.is_some()
            || (f.token_contract.is_none() && f.needs.is_empty() && f.gives.is_empty())
            || program
                .scopes
                .iter()
                .any(|(enter, exit)| f.name == *enter || f.name == *exit)
        {
            return Err(format!(
                "{}: invalid erased resource-step signature",
                f.name
            ));
        }
        let mut dependencies = Vec::new();
        if let Some(body) = &f.body {
            callees(body, &mut dependencies).map_err(|()| {
                format!("{}: runtime operation in an erased resource step", f.name)
            })?;
        }
        requests.insert(
            Step::Free(&f.name),
            Requests::new(dependencies, || {
                generic.map_or_else(Scope::default, |member| {
                    member_scope(&Scope::default(), member)
                })
            }),
        );
    }
    for interface in &program.generics.traits {
        for member in &interface.members {
            if let Some(dependencies) =
                check_member(member, &interface.indices, true, has_resource)?
            {
                requests.insert(
                    Step::Default(&interface.name, &member.definition.name),
                    Requests::new(dependencies, || {
                        member_scope(&trait_scope(interface), member)
                    }),
                );
            }
        }
    }
    for implementation in &program.generics.impls {
        for member in &implementation.members {
            if let Some(dependencies) =
                check_member(member, &implementation.indices, false, has_resource)?
            {
                requests.insert(
                    Step::Implementation(&implementation.name, &member.definition.name),
                    Requests::new(dependencies, || {
                        member_scope(&impl_scope(implementation), member)
                    }),
                );
            }
        }
    }
    if requests.values().any(|calls| calls.scope.is_some()) {
        crate::generics::matching::check_coherence(&program.generics.impls)?;
        crate::generics::termination::check(program)?;
        let mut environment = Environment::new(program);
        for calls in requests.values_mut() {
            let Some(scope) = calls.scope.take() else {
                continue;
            };
            let mut selected = Vec::new();
            for dependency in std::mem::take(&mut calls.dependencies) {
                match dependency {
                    Dependency::Body(_) => selected.push(dependency),
                    Dependency::Member(target) => {
                        selected_members(&mut environment, &scope, target, &mut selected)?;
                    }
                }
            }
            calls.dependencies = selected;
        }
    }
    let mut marks = FxMap::default();
    for name in requests.keys().copied() {
        visit(name, &requests, &mut marks)?;
    }
    Ok(())
}

fn selected_members<'a>(
    environment: &mut Environment<'a>,
    scope: &Scope,
    target: &'a CallTarget,
    steps: &mut Vec<Dependency<'a>>,
) -> Result<(), String> {
    let CallTarget::Member(application, name, ..) = target else {
        unreachable!("only member targets need dispatch edges");
    };
    let interface = environment
        .program
        .generics
        .traits
        .iter()
        .find(|interface| interface.name == application.name)
        .ok_or("unknown resource trait")?;
    let member = interface
        .members
        .iter()
        .find(|member| member.definition.name == *name)
        .ok_or("unknown resource trait member")?;
    if !member.logical
        || !member.definition.resource_step
        || member.definition.token_contract.is_none()
    {
        return Err("a resource step must call another resource step".into());
    }
    let fallback = member
        .definition
        .body
        .is_some()
        .then_some(Step::Default(&interface.name, name));
    match environment.evidence(scope, application)? {
        Evidence::Implementation(implementation, _) => {
            let selected = if implementation
                .members
                .iter()
                .any(|member| member.definition.name == *name)
            {
                Some(Step::Implementation(&implementation.name, name))
            } else {
                fallback
            };
            steps.push(Dependency::Body(selected.ok_or("missing resource body")?));
        }
        Evidence::Bound => {
            steps.extend(fallback.map(Dependency::Body));
            steps.extend(
                environment
                    .program
                    .generics
                    .impls
                    .iter()
                    .filter(|implementation| {
                        implementation.application.name == application.name
                            && implementation
                                .members
                                .iter()
                                .any(|member| member.definition.name == *name)
                    })
                    .map(|implementation| {
                        Dependency::Body(Step::Implementation(&implementation.name, name))
                    }),
            );
        }
    }
    Ok(())
}

fn check_member<'a>(
    member: &'a GenericFnDecl,
    parent_indices: &[String],
    declared: bool,
    has_resource: bool,
) -> Result<Option<Vec<Dependency<'a>>>, String> {
    let f = &member.definition;
    let Some(signature) = &f.token_contract else {
        return Ok(None);
    };
    let execution_kind = if f.resource_step {
        member.logical
            && f.params.is_empty()
            && f.ret == Ty::Unit
            && f.typed_postcondition.is_none()
    } else {
        !member.logical
    };
    if !(execution_kind
        && f.linkage == Linkage::Internal
        && f.ret_mode == Mode::Val
        && f.trusted.is_none()
        && f.needs.is_empty()
        && f.gives.is_empty()
        && f.needs_p.is_empty()
        && f.gives_p.is_empty()
        && f.intrinsic.is_none()
        && f.lparams.is_empty()
        && f.lresults.is_empty()
        && signature.index_inputs == parent_indices
        && !signature.has_record_ports()
        && (parent_indices.is_empty() || f.resource_step)
        && has_resource
        && (declared || f.body.is_some()))
        || (signature.needs.is_empty()
            && signature.results.is_empty()
            && signature.gives.is_empty())
    {
        return Err(format!("{}: invalid typed resource member", f.name));
    }
    if f.resource_step
        && let Some(body) = &f.body
    {
        let mut dependencies = Vec::new();
        callees(body, &mut dependencies).map_err(|()| {
            format!(
                "{}: unsupported operation in a typed resource member",
                f.name
            )
        })?;
        return Ok(Some(dependencies));
    }
    Ok(None)
}

fn callees<'a>(body: &'a Stmt, dependencies: &mut Vec<Dependency<'a>>) -> Result<(), ()> {
    match body {
        Stmt::TokenStep(step) => match step.as_ref() {
            crate::TokenStep::Call(name, ..) => {
                dependencies.push(Dependency::Body(Step::Free(name)))
            }
            crate::TokenStep::CallInstance(CallTarget::Function(name, ..), ..) => {
                dependencies.push(Dependency::Body(Step::Free(name)));
            }
            crate::TokenStep::CallInstance(target @ CallTarget::Member(..), ..) => {
                dependencies.push(Dependency::Member(target))
            }
            crate::TokenStep::RuntimeCall(..)
            | crate::TokenStep::RuntimeCallInstance(..)
            | crate::TokenStep::RuntimeReturn(..)
            | crate::TokenStep::Snapshot(..)
            | crate::TokenStep::CaptureSnapshot(..) => return Err(()),
            _ => {}
        },
        Stmt::Skip | Stmt::Prove(_) | Stmt::Let(..) | Stmt::Ret(Operand::Unit, _) => {}
        Stmt::Step(name, ..) | Stmt::StepInstance(CallTarget::Function(name, ..), ..) => {
            dependencies.push(Dependency::Body(Step::Free(name)))
        }
        Stmt::Block(statements) => {
            for statement in statements {
                callees(statement, dependencies)?;
            }
        }
        Stmt::LogicalIf(_, yes, no) => {
            callees(yes, dependencies)?;
            callees(no, dependencies)?;
        }
        _ => return Err(()),
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum Mark {
    Active,
    Checked,
}

fn visit<'a>(
    root: Step<'a>,
    graph: &FxMap<Step<'a>, Requests<'a>>,
    marks: &mut FxMap<Step<'a>, Mark>,
) -> Result<(), String> {
    match marks.get(&root) {
        Some(Mark::Active) => return Err("cyclic erased resource steps".into()),
        Some(Mark::Checked) => return Ok(()),
        None => {}
    }
    let callees = graph
        .get(&root)
        .ok_or_else(|| format!("{}: no resource-step declaration", root.name()))?;
    marks.insert(root, Mark::Active);
    for callee in &callees.dependencies {
        let Dependency::Body(callee) = callee else {
            return Err("missing selected resource member".into());
        };
        visit(*callee, graph, marks)?;
    }
    marks.insert(root, Mark::Checked);
    Ok(())
}
