//! Validate signatures and implementation metadata before using any evidence.
use super::catalog::Catalog;
use super::environment::{Environment, Scope};
use super::model::*;
use super::substitute::Substitution;
use proverb_layered::List;
use std::convert::Infallible;
use std::sync::Arc;

type Result<T> = std::result::Result<T, String>;

pub fn check_data(catalog: &Catalog, d: &DataDecl) -> Result<()> {
    let scope = Scope {
        parameters: d.parameters.clone(),
        bounds: d.bounds.clone(),
    };
    let mut env = Environment::new(catalog, &scope);
    d.bounds
        .iter()
        .try_for_each(|b| env.application_well_formed(b))
}

/// Check what a struct or enum holds, where its bounds are checked already.
pub fn check_fields(catalog: &Catalog, d: &DataDecl) -> Result<()> {
    let scope = Scope {
        parameters: d.parameters.clone(),
        bounds: d.bounds.clone(),
    };
    let mut env = Environment::new(catalog, &scope);
    d.fields.iter().try_for_each(|t| env.well_formed(t))
}

pub fn check_trait(catalog: &Catalog, t: &TraitDecl) -> Result<()> {
    let own = TraitApplication {
        interface: t.id,
        receiver: Ty::Param(Param::Own),
        types: t.parameters.iter().map(|p| Ty::Param(p.name)).collect(),
        indices: t.indices.iter().copied().map(Term::Var).collect(),
    };
    let scope = Scope {
        parameters: std::iter::once(TypeParameter {
            name: Param::Own,
            asked: Asked {
                send: t.send,
                ..Asked::default()
            },
        })
        .chain(t.parameters.iter().cloned())
        .collect(),
        bounds: std::iter::once(own)
            .chain(t.bounds.iter().cloned())
            .collect(),
    };
    let mut env = Environment::new(catalog, &scope);
    for b in t.associated.iter().flat_map(|a| &a.bounds).chain(&t.bounds) {
        env.application_well_formed(b)?;
    }
    Ok(())
}

/// Check one implementation against its trait, whose declaration and those of
/// everything the implementation names are checked already.
pub fn check_implementation(catalog: &Catalog, t: &TraitDecl, d: &ImplDecl) -> Result<()> {
    if matches!(d.application.receiver, Ty::Param(_)) {
        return Err("a general blanket implementation is not permitted".into());
    }
    let scope = Scope {
        parameters: d.parameters.clone(),
        bounds: d.bounds.clone(),
    };
    let mut env = Environment::new(catalog, &scope);
    env.application_well_formed(&d.application)?;
    for b in &d.bounds {
        env.application_well_formed(b)?;
    }
    let subst = Substitution::of_trait(t, &d.application);
    for b in &t.bounds {
        env.evidence(&subst.application(b))?;
    }
    if d.associated.len() != t.associated.len() {
        return Err("associated definitions do not match the trait".into());
    }
    for a in &t.associated {
        let definition = d
            .associated
            .iter()
            .find(|v| v.token == a.token)
            .ok_or("missing associated definition")?;
        if definition.indices.len() != a.indices.len() {
            return Err("wrong logical parameter count of an associated type".into());
        }
        let value = &definition.value;
        env.well_formed(value)?;
        if env.missing_class(a.asked, value)?.is_some() {
            return Err("an associated type lacks a class that is required of it".into());
        }
        let own: List<_> = definition.indices.iter().copied().map(Term::Var).collect();
        let projection = Ty::Assoc(
            t.id,
            Arc::new(d.application.receiver.clone()),
            d.application.types.clone(),
            d.application.indices.clone(),
            a.token,
            own.clone(),
        );
        let subst = subst.clone().at_member(&a.indices, &own);
        for b in &a.bounds {
            let mut b = subst.application(b);
            b.receiver = replace_type(&b.receiver, &projection, value);
            for t in &mut b.types {
                *t = replace_type(t, &projection, value);
            }
            // The tuple rule provides structural evidence for associated
            // permissions without a user dictionary (perm.fungible.builtin).
            if b.types.is_empty()
                && b.indices.is_empty()
                && catalog.interface(b.interface).is_some_and(|t| t.fungible)
            {
                let mut pending = vec![b.receiver.clone()];
                while let Some(receiver) = pending.pop() {
                    match receiver {
                        Ty::Apply(Data::Tuple, parts, _) => pending.extend(parts),
                        other => {
                            b.receiver = other;
                            env.evidence(&b)?;
                        }
                    }
                }
            } else {
                env.evidence(&b)?;
            }
        }
    }
    Ok(())
}

/// `t` with every `old` in it replaced by `new`.
fn replace_type(t: &Ty, old: &Ty, new: &Ty) -> Ty {
    struct Replace<'a>(&'a Ty, &'a Ty);
    impl Change for Replace<'_> {
        type Error = Infallible;
        fn ty(&mut self, t: &Ty) -> std::result::Result<Option<Ty>, Infallible> {
            if t == self.0 {
                return Ok(Some(self.1.clone()));
            }
            self.parts(t)
        }
    }
    let Ok(changed) = Replace(old, new).ty(t);
    changed.unwrap_or_else(|| t.clone())
}
