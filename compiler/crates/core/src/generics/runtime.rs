//! Resolution of executable declarations, shared by runtime strategies. The
//! declaration and substitution stay separate so development compilation can
//! compile a body once and instantiate only its dictionary/layout recipes.
use super::{
    calls,
    environment::{Environment, Evidence, Scope},
    substitute::Substitution,
};
use crate::syntax::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Identity {
    Function(String),
    ImplementationMember(String, String),
    DefaultMember(String, String),
}
pub struct Template<'p> {
    pub identity: Identity,
    pub definition: &'p FnDecl,
    pub substitution: Substitution,
}

pub fn template<'p>(
    env: &mut Environment<'p>,
    target: &CallTarget,
) -> Result<Template<'p>, String> {
    let indexed = match target {
        CallTarget::Function(..) => false,
        CallTarget::Member(a, _, _, is) => !is.is_empty() || !a.indices.is_empty(),
    };
    if indexed {
        return Err("indexed runtime entries require retained logical metadata".into());
    }
    let resolved = calls::resolve(env, &Scope::default(), target)?;
    if resolved.logical {
        return Err("a logical declaration has no runtime entry".into());
    }
    let result = match target {
        CallTarget::Function(name, types, indices) => {
            let f = env
                .program
                .generics
                .functions
                .iter()
                .find(|f| f.definition.name == *name)
                .ok_or("unknown generic function")?;
            Template {
                identity: Identity::Function(name.clone()),
                definition: &f.definition,
                substitution: free_arguments(f, types, indices)?,
            }
        }
        CallTarget::Member(app, name, types, indices) => {
            if !indices.is_empty() || !app.indices.is_empty() {
                return Err("indexed runtime entries require retained logical metadata".into());
            }
            let Evidence::Implementation(d, matching) = env.evidence(&Scope::default(), app)?
            else {
                return Err("runtime trait dispatch is abstract".into());
            };
            if let Some(m) = d.members.iter().find(|m| m.definition.name == *name) {
                let mut subst = matching.substitution;
                if m.parameters
                    .iter()
                    .any(|p| subst.types.contains_key(&p.name))
                {
                    return Err("runtime member binder freshening is not implemented".into());
                }
                subst.types.extend(
                    m.parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(types.clone()),
                );
                Template {
                    identity: Identity::ImplementationMember(d.name.clone(), name.clone()),
                    definition: &m.definition,
                    substitution: subst,
                }
            } else {
                let tr = env
                    .program
                    .generics
                    .traits
                    .iter()
                    .find(|t| t.name == app.name)
                    .ok_or("unknown trait")?;
                let m = tr
                    .members
                    .iter()
                    .find(|m| m.definition.name == *name)
                    .ok_or("unknown member")?;
                let mut subst = Substitution::default();
                subst.types.insert("Self".into(), app.receiver.clone());
                subst.types.extend(
                    tr.parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(app.types.clone()),
                );
                if m.parameters
                    .iter()
                    .any(|p| subst.types.contains_key(&p.name))
                {
                    return Err("runtime member binder freshening is not implemented".into());
                }
                subst.types.extend(
                    m.parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(types.clone()),
                );
                Template {
                    identity: Identity::DefaultMember(tr.name.clone(), name.clone()),
                    definition: &m.definition,
                    substitution: subst,
                }
            }
        }
    };
    if result.definition.body.is_none() && result.definition.intrinsic.is_none() {
        return Err("a generic primitive needs a validated runtime intrinsic binding".into());
    }
    if result.definition.ret_mode != Mode::Val
        && !(result.definition.ret_mode == Mode::Shr
            && result.definition.body.is_some()
            && matches!(target, CallTarget::Function(..)))
        && !result
            .definition
            .intrinsic
            .is_some_and(|i| i.lifetime_accessor().is_some())
    {
        return Err("generic accessor runtime adapters are not implemented".into());
    }
    Ok(result)
}

pub(super) fn free_arguments(
    f: &GenericFnDecl,
    types: &[Ty],
    indices: &[Term],
) -> Result<Substitution, String> {
    if indices
        .iter()
        .any(|arg| !matches!(arg, Term::Var(_) | Term::Const(_)))
    {
        return Err("runtime compilation requires named logical arguments".into());
    }
    // Original Core checked the contract of the exact application. Carry
    // the same arguments while constructing the executable body.
    Ok(Substitution {
        types: f
            .parameters
            .iter()
            .map(|p| p.name.clone())
            .zip(types.iter().cloned())
            .collect(),
        indices: f
            .definition
            .lparams
            .iter()
            .cloned()
            .zip(indices.iter().cloned())
            .collect(),
    })
}
