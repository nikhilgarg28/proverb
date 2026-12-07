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
        ..Substitution::default()
    }
}

pub(super) fn resolve_call<'a>(
    program: &'a Program,
    scope: &Scope,
    target: &CallTarget,
    depth: usize,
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
    if !resolved.logical || !resolved.signature.resource_step {
        return Err("typed token member needs the erased resource signature".into());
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
    })
}

fn check_contract(
    environment: &mut Environment<'_>,
    implementation: &ImplDecl,
    member: &GenericFnDecl,
    actual: &TokenContract,
) -> Result<()> {
    let interface = environment
        .program
        .generics
        .traits
        .iter()
        .find(|t| t.name == implementation.application.name)
        .ok_or("typed token member needs a declared trait")?;
    let declared = interface
        .members
        .iter()
        .find(|m| m.definition.name == member.definition.name)
        .ok_or("typed token member needs a declared signature")?;
    let expected = declared
        .definition
        .token_contract
        .as_ref()
        .ok_or("typed token member cannot change the declared contract")?;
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
    for implementation in &program.generics.impls {
        for member in &implementation.members {
            if let Some(contract) = &member.definition.token_contract {
                check_contract(&mut environment, implementation, member, contract)?;
            }
        }
    }
    Ok(())
}
