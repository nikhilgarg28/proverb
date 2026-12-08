//! Project a typed erased member's declared token telescope into a checked
//! caller or implementation scope.
use super::*;
use crate::generics::calls;
use crate::{ImplDecl, TokenParam, TraitDecl};

fn member_types(
    interface: &TraitDecl,
    application: &TraitApplication,
    member: &GenericFnDecl,
    arguments: impl IntoIterator<Item = Ty>,
) -> Substitution {
    Substitution {
        types: std::iter::once(("Self".into(), application.receiver.clone()))
            .chain(
                interface
                    .parameters
                    .iter()
                    .map(|p| p.name.clone())
                    .zip(application.types.iter().cloned()),
            )
            .chain(
                member
                    .parameters
                    .iter()
                    .map(|p| p.name.clone())
                    .zip(arguments),
            )
            .collect(),
        indices: interface
            .indices
            .iter()
            .cloned()
            .zip(application.indices.iter().cloned())
            .collect(),
    }
}

pub(super) fn resolve_call<'a>(
    program: &'a Program,
    scope: &Scope,
    target: &CallTarget,
    depth: usize,
    runtime: bool,
) -> Result<(&'a TokenContract, Vec<Term>, Substitution)> {
    let CallTarget::Member(application, name, arguments, _) = target else {
        unreachable!("the token caller selected a member target");
    };
    let interface = program
        .generics
        .traits
        .iter()
        .find(|t| t.name == application.name)
        .ok_or("typed token member needs a declared trait")?;
    let member = interface
        .members
        .iter()
        .find(|m| m.definition.name == *name)
        .ok_or("typed token member needs a declared signature")?;
    let contract = member
        .definition
        .token_contract
        .as_ref()
        .ok_or("typed token member needs a contract")?;
    let mut environment = Environment::new(program);
    let resolved = calls::resolve(&mut environment, scope, target)?;
    if resolved.logical == runtime || resolved.signature.resource_step == runtime {
        return Err("a typed call must match the callee's execution kind".into());
    }
    let declaration = member_scope(&trait_scope(interface), member);
    let substitution = member_types(interface, application, member, arguments.iter().cloned());
    let witnesses = witness_arguments(
        &mut environment,
        scope,
        &declaration.parameters,
        &declaration.bounds,
        &substitution,
        depth,
    )?;
    Ok((contract, witnesses, substitution))
}

fn shape(
    environment: &mut Environment<'_>,
    scope: &Scope,
    declaration: &Scope,
    substitution: &Substitution,
    contract: &TokenContract,
) -> Result<TokenContract> {
    if contract.has_record_ports() || !contract.post_record_domains.is_empty() {
        return Err("record ports on trait members are unsupported".into());
    }
    let witnesses = witness_arguments(
        environment,
        scope,
        &declaration.parameters,
        &declaration.bounds,
        substitution,
        0,
    )?;
    let term = |locals, term| substitute(&result_images(&witnesses, locals)?, term);
    let mut token = |locals, ty| {
        let images = result_images(&witnesses, locals)?;
        Token::instantiate_in(ty, &images, environment, scope, Some(substitution))
            .map(Token::into_type)
    };
    let inputs = contract.domains.len();
    Ok(TokenContract {
        index_inputs: vec![],
        shared_records: vec![],
        owned_records: vec![],
        mutable_records: vec![],
        post_record_domains: vec![],
        domains: contract
            .domains
            .iter()
            .enumerate()
            .map(|(i, ty)| term(i, ty))
            .collect::<Result<_>>()?,
        needs: contract
            .needs
            .iter()
            .map(|param| {
                Ok(TokenParam {
                    name: String::new(),
                    mode: param.mode,
                    ty: token(inputs, &param.ty)?,
                })
            })
            .collect::<Result<_>>()?,
        results: contract
            .results
            .iter()
            .enumerate()
            .map(|(i, ty)| term(inputs + i, ty))
            .collect::<Result<_>>()?,
        gives: contract
            .gives
            .iter()
            .map(|ty| token(inputs + contract.results.len(), ty))
            .collect::<Result<_>>()?,
        record_gives: vec![],
        record_result_indices: vec![],
    })
}

fn check_contract(
    environment: &mut Environment<'_>,
    implementation: &ImplDecl,
    interface: &TraitDecl,
    declared: &GenericFnDecl,
    member: &GenericFnDecl,
    expected: &TokenContract,
    actual: &TokenContract,
) -> Result<()> {
    if !implementation
        .application
        .indices
        .iter()
        .map(|term| match term {
            crate::Term::Var(name) => Some(name),
            _ => None,
        })
        .eq(implementation.indices.iter().map(Some))
    {
        return Err("typed token implementation must preserve the index input order".into());
    }
    let declaration = member_scope(&trait_scope(interface), declared);
    let scope = member_scope(&impl_scope(implementation), member);
    let arguments = member.parameters.iter().map(|p| Ty::Param(p.name.clone()));
    let substitution = member_types(interface, &implementation.application, declared, arguments);
    let expected = shape(environment, &scope, &declaration, &substitution, expected)?;
    let identity = Substitution {
        types: scope
            .parameters
            .iter()
            .map(|p| (p.name.clone(), Ty::Param(p.name.clone())))
            .collect(),
        ..Substitution::default()
    };
    let actual = shape(environment, &scope, &scope, &identity, actual)?;
    if expected != actual {
        return Err(
            "typed token member must preserve the declared contract after substitution".into(),
        );
    }
    Ok(())
}

pub(super) fn check_contracts(program: &Program) -> Result<()> {
    let has_token_member = program
        .generics
        .traits
        .iter()
        .flat_map(|t| &t.members)
        .chain(program.generics.impls.iter().flat_map(|d| &d.members))
        .any(|f| f.definition.token_contract.is_some());
    if !has_token_member {
        return Ok(());
    }
    crate::generics::matching::check_coherence(&program.generics.impls)?;
    crate::generics::termination::check(program)?;
    let mut environment = Environment::new(program);
    let contracts: crate::intern::FxMap<_, _> = program
        .generics
        .traits
        .iter()
        .flat_map(|interface| {
            interface.members.iter().filter_map(move |member| {
                let contract = member.definition.token_contract.as_ref()?;
                Some((
                    (interface.name.as_str(), member.definition.name.as_str()),
                    (interface, member, contract),
                ))
            })
        })
        .collect();
    for implementation in &program.generics.impls {
        for member in &implementation.members {
            let expected = contracts.get(&(
                implementation.application.name.as_str(),
                member.definition.name.as_str(),
            ));
            match (expected.copied(), member.definition.token_contract.as_ref()) {
                (Some((interface, declared, expected)), Some(actual)) => {
                    check_contract(
                        &mut environment,
                        implementation,
                        interface,
                        declared,
                        member,
                        expected,
                        actual,
                    )?;
                }
                (None, None) => (),
                _ => return Err("a typed token member must preserve the declared contract".into()),
            }
        }
    }
    Ok(())
}
