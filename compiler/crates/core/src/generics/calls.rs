use super::environment::{Environment, Evidence, Scope};
use super::substitute::{
    Substitution, fresh_signature, index_variables, substitute_parent, term_variables,
    type_variables,
};
use crate::syntax::*;
use std::collections::BTreeSet;

type Result<T> = std::result::Result<T, String>;

pub fn check_scope_pair(program: &Program, enter: &CallTarget, exit: &CallTarget) -> Result<()> {
    let (CallTarget::Function(enter, _, _), CallTarget::Function(exit, _, _)) = (enter, exit)
    else {
        return Err("a scope instance requires two registered function declarations".into());
    };
    if program
        .scopes
        .iter()
        .any(|(start, finish)| start == enter && finish == exit)
    {
        Ok(())
    } else {
        Err("the enter and exit instances belong to different scopes".into())
    }
}

/// This identity is retained alongside the signature. A generated signature
/// does not authorize a different implementation body or intrinsic binding.
#[derive(Clone, Debug)]
pub enum Origin {
    Function(String),
    AbstractMember(TraitApplication, String),
    Implementation {
        implementation: String,
        member: String,
        uses_default: bool,
    },
}

#[derive(Clone)]
pub struct ResolvedCall {
    pub signature: FnDecl,
    pub origin: Origin,
    pub type_arguments: Vec<Ty>,
    pub logical_arguments: Vec<Term>,
    pub logical: bool,
}

pub fn instantiate(
    env: &mut Environment<'_>,
    scope: &Scope,
    template: &GenericFnDecl,
    args: &[Ty],
    indices: &[Term],
) -> Result<FnDecl> {
    let mut avoid_types: BTreeSet<_> = scope.parameters.iter().map(|p| p.name.clone()).collect();
    let mut avoid_terms = BTreeSet::new();
    for t in args {
        type_variables(t, &mut avoid_types);
        index_variables(t, &mut avoid_terms);
        env.well_formed(scope, t)?;
        if !env.program.generics.permissions.is_empty()
            && !template.logical
            && !template.definition.permission_step
        {
            let ty = env.normalize(scope, t)?;
            env.check_runtime_type(&ty)?;
        }
    }
    for t in indices {
        term_variables(t, &mut avoid_terms);
    }
    let f = fresh_signature(template, avoid_types, avoid_terms);
    let mut subst = env.arguments(scope, &f.parameters, args)?;
    if indices.len() != f.definition.lparams.len() {
        return Err(format!(
            "{}: wrong logical argument count",
            f.definition.name
        ));
    }
    subst.indices.extend(
        f.definition
            .lparams
            .iter()
            .cloned()
            .zip(indices.iter().cloned()),
    );
    for b in &f.bounds {
        env.evidence(scope, &subst.application(b))?;
    }
    for (a, b) in &f.equalities {
        if env.normalize(scope, &subst.ty(a))? != env.normalize(scope, &subst.ty(b))? {
            return Err(format!(
                "{}: an associated equality is not established",
                f.definition.name
            ));
        }
    }
    let mut signature = env.normalize_signature(scope, &subst.function(&f.definition))?;
    // All logical arguments were explicitly supplied and substituted. They
    // must not be inferred a second time from runtime arguments.
    signature.lparams.clear();
    Ok(signature)
}

pub fn resolve(
    env: &mut Environment<'_>,
    scope: &Scope,
    target: &CallTarget,
) -> Result<ResolvedCall> {
    match target {
        CallTarget::Function(name, types, indices) => {
            let f = env
                .program
                .generics
                .functions
                .iter()
                .find(|f| f.definition.name == *name)
                .ok_or_else(|| format!("unknown generic function {name}"))?;
            let signature = instantiate(env, scope, f, types, indices)?;
            Ok(ResolvedCall {
                signature,
                origin: Origin::Function(name.clone()),
                type_arguments: types.clone(),
                logical_arguments: indices.clone(),
                logical: f.logical,
            })
        }
        CallTarget::Member(app, name, types, indices) => {
            env.application_well_formed(scope, app)?;
            let trait_decl = env
                .program
                .generics
                .traits
                .iter()
                .find(|d| d.name == app.name)
                .ok_or_else(|| format!("unknown trait {}", app.name))?;
            let declared = trait_decl
                .members
                .iter()
                .find(|m| m.definition.name == *name)
                .ok_or_else(|| format!("unknown trait member {name}"))?;
            if !env.program.generics.permissions.is_empty()
                && !declared.logical
                && !declared.definition.permission_step
            {
                for ty in std::iter::once(&app.receiver).chain(&app.types) {
                    let ty = env.normalize(scope, ty)?;
                    env.check_runtime_type(&ty)?;
                }
            }
            let mut parent = env.arguments(scope, &trait_decl.parameters, &app.types)?;
            parent.types.insert("Self".into(), app.receiver.clone());
            parent.indices.extend(
                trait_decl
                    .indices
                    .iter()
                    .cloned()
                    .zip(app.indices.iter().cloned()),
            );
            let method = substitute_parent(&parent, declared);
            let signature = instantiate(env, scope, &method, types, indices)?;
            match env.evidence(scope, app)? {
                Evidence::Bound => Ok(ResolvedCall {
                    signature,
                    origin: Origin::AbstractMember((**app).clone(), name.clone()),
                    type_arguments: std::iter::once(app.receiver.clone())
                        .chain(app.types.iter().cloned())
                        .chain(types.iter().cloned())
                        .collect(),
                    logical_arguments: app.indices.iter().chain(indices).cloned().collect(),
                    logical: declared.logical,
                }),
                Evidence::Implementation(d, m) => {
                    let uses_default = !d.members.iter().any(|m| m.definition.name == *name);
                    if uses_default && declared.definition.body.is_none() {
                        return Err(format!("{}: missing member {name}", d.name));
                    }
                    let type_arguments = d
                        .parameters
                        .iter()
                        .map(|p| {
                            m.substitution
                                .types
                                .get(&p.name)
                                .cloned()
                                .ok_or_else(|| format!("undetermined parameter {}", p.name))
                        })
                        .collect::<Result<Vec<_>>>()?;
                    let logical_arguments = d
                        .indices
                        .iter()
                        .map(|n| {
                            m.substitution
                                .indices
                                .get(n)
                                .cloned()
                                .ok_or_else(|| format!("undetermined logical parameter {n}"))
                        })
                        .collect::<Result<Vec<_>>>()?;
                    Ok(ResolvedCall {
                        signature,
                        origin: Origin::Implementation {
                            implementation: d.name.clone(),
                            member: name.clone(),
                            uses_default,
                        },
                        type_arguments: type_arguments
                            .into_iter()
                            .chain(types.iter().cloned())
                            .collect(),
                        logical_arguments: logical_arguments
                            .into_iter()
                            .chain(indices.iter().cloned())
                            .collect(),
                        logical: declared.logical,
                    })
                }
            }
        }
    }
}

pub fn member_scope(parent: &Scope, m: &GenericFnDecl) -> Scope {
    let mut s = parent.clone();
    s.parameters.extend(m.parameters.clone());
    s.bounds.extend(m.bounds.clone());
    s.equalities.extend(m.equalities.clone());
    s
}

pub fn member_at(t: &TraitDecl, a: &TraitApplication, m: &GenericFnDecl) -> GenericFnDecl {
    let mut parent = Substitution::default();
    parent.types.insert("Self".into(), a.receiver.clone());
    parent.types.extend(
        t.parameters
            .iter()
            .map(|p| p.name.clone())
            .zip(a.types.iter().cloned()),
    );
    parent
        .indices
        .extend(t.indices.iter().cloned().zip(a.indices.iter().cloned()));
    substitute_parent(&parent, m)
}

fn signature_binders(f: &FnDecl) -> Vec<String> {
    f.lparams
        .iter()
        .chain(&f.lresults)
        .chain(f.params.iter().map(|p| &p.name))
        .chain(f.needs.iter().map(|p| &p.name))
        .chain(f.gives.iter().map(|(n, _)| n))
        .cloned()
        .chain(
            f.params
                .iter()
                .chain(&f.needs)
                .map(|p| format!("final {}", p.name)),
        )
        .collect()
}

pub fn exact_signature(
    env: &mut Environment<'_>,
    parent: &Scope,
    expected: &GenericFnDecl,
    actual: &GenericFnDecl,
) -> Result<()> {
    let (e, a) = (&expected.definition, &actual.definition);
    if e.permission_step != a.permission_step {
        return Err("member implementation changes the trait member's execution mode".into());
    }
    if expected.logical != actual.logical
        || expected.parameters.len() != actual.parameters.len()
        || expected
            .parameters
            .iter()
            .zip(&actual.parameters)
            .any(|(e, a)| (e.copy, e.discard) != (a.copy, a.discard))
        || e.params.len() != a.params.len()
        || e.needs.len() != a.needs.len()
        || e.gives.len() != a.gives.len()
        || e.lparams.len() != a.lparams.len()
        || e.lresults.len() != a.lresults.len()
    {
        return Err(
            "member signature has different parameters, modes, classes or logical results".into(),
        );
    }
    let subst = Substitution {
        types: expected
            .parameters
            .iter()
            .map(|p| p.name.clone())
            .zip(actual.parameters.iter().map(|p| Ty::Param(p.name.clone())))
            .collect(),
        indices: signature_binders(e)
            .into_iter()
            .zip(signature_binders(a).into_iter().map(Term::Var))
            .collect(),
    };
    let scope = member_scope(parent, actual);
    let e = env.normalize_signature(&scope, &subst.function(e))?;
    let a = env.normalize_signature(&scope, a)?;
    let same_typed_contract = match (&e.typed_postcondition, &a.typed_postcondition) {
        (Some(e), Some(a)) => {
            e.models == a.models
                && e.evidence == a.evidence
                && e.requirement == a.requirement
                && e.condition == a.condition
        }
        (None, None) => true,
        _ => false,
    };
    let shape = |ps: &[Param]| {
        ps.iter()
            .map(|p| (p.mode, p.ty.clone()))
            .collect::<Vec<_>>()
    };
    if shape(&e.params) != shape(&a.params)
        || shape(&e.needs) != shape(&a.needs)
        || e.gives
            .iter()
            .map(|(_, t)| t)
            .ne(a.gives.iter().map(|(_, t)| t))
        || e.ret != a.ret
        || e.ret_mode != a.ret_mode
        || e.needs_p != a.needs_p
        || e.gives_p != a.gives_p
        || e.linkage != a.linkage
        || !same_typed_contract
        || expected
            .bounds
            .iter()
            .map(|b| subst.application(b))
            .ne(actual.bounds.iter().cloned())
        || expected
            .equalities
            .iter()
            .map(|(a, b)| (subst.ty(a), subst.ty(b)))
            .ne(actual.equalities.iter().cloned())
    {
        return Err("member signature must exactly match the trait declaration after substitution and renaming".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_signature_preserves_execution_mode() {
        let fixture = crate::Fixture::from_json(include_str!(
            "../../../../../litmus-core/runtime-member-retains-its-execution-mode.accept.json"
        ))
        .unwrap();
        let mut env = Environment::new(&fixture.program);
        let mut expected = fixture.program.generics.traits[0].members[0].clone();
        let mut provided = fixture.program.generics.impls[0].members[0].clone();
        let scope = Scope::default();
        exact_signature(&mut env, &scope, &expected, &provided).unwrap();
        for (declared, implemented) in [(false, true), (true, false)] {
            expected.definition.permission_step = declared;
            provided.definition.permission_step = implemented;
            assert_eq!(
                exact_signature(&mut env, &scope, &expected, &provided).unwrap_err(),
                "member implementation changes the trait member's execution mode",
            );
        }
    }
}
