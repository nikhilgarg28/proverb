//! Validate signatures and implementation metadata before using any evidence.
use super::environment::{Environment, Scope};
use super::model::*;
use super::substitute::Substitution;
use std::collections::BTreeSet;

type Result<T> = std::result::Result<T, String>;
fn unique<'a>(description: &str, names: impl IntoIterator<Item = &'a str>) -> Result<()> {
    let mut seen = BTreeSet::new();
    for n in names {
        if !seen.insert(n) {
            return Err(format!("duplicate {description}: {n}"));
        }
    }
    Ok(())
}
pub fn trait_application(t: &TraitDecl) -> TraitApplication {
    TraitApplication {
        name: t.name.clone(),
        receiver: Ty::Param("Self".into()),
        types: t
            .parameters
            .iter()
            .map(|p| Ty::Param(p.name.clone()))
            .collect(),
        indices: t.indices.iter().cloned().map(Term::Var).collect(),
    }
}
pub fn trait_scope(t: &TraitDecl) -> Scope {
    Scope {
        parameters: std::iter::once(TypeParameter {
            name: "Self".into(),
            copy: false,
            discard: false,
        })
        .chain(t.parameters.clone())
        .collect(),
        bounds: std::iter::once(trait_application(t))
            .chain(t.bounds.clone())
            .collect(),
    }
}
pub fn impl_scope(d: &ImplDecl) -> Scope {
    Scope {
        parameters: d.parameters.clone(),
        bounds: d.bounds.clone(),
    }
}
pub fn check_declarations(program: &Declarations) -> Result<Environment<'_>> {
    let g = program;
    unique(
        "type declaration",
        program
            .atoms
            .iter()
            .map(|d| d.name.as_str())
            .chain(g.structs.iter().map(|d| d.definition.name.as_str()))
            .chain(g.permissions.iter().map(|d| d.name.as_str())),
    )?;
    unique(
        "trait declaration",
        g.traits.iter().map(|d| d.name.as_str()),
    )?;
    unique(
        "implementation declaration",
        g.impls.iter().map(|d| d.name.as_str()),
    )?;
    let mut env = Environment::new(program);
    for d in &g.permissions {
        unique(
            "permission type parameter",
            d.parameters.iter().map(|p| p.name.as_str()),
        )?;
        unique(
            "permission logical parameter",
            d.indices.iter().map(String::as_str),
        )?;
        let scope = Scope {
            parameters: d.parameters.clone(),
            bounds: d.bounds.clone(),
        };
        for bound in &d.bounds {
            env.application_well_formed(&scope, bound)?;
        }
    }
    let aggregates = g.structs.iter().map(|d| {
        (
            &d.parameters,
            &d.indices,
            &d.bounds,
            d.definition
                .fields
                .iter()
                .map(|(_, t)| t)
                .collect::<Vec<_>>(),
        )
    });
    for (parameters, indices, bounds, fields) in aggregates {
        unique(
            "aggregate type parameter",
            parameters.iter().map(|p| p.name.as_str()),
        )?;
        unique(
            "aggregate logical parameter",
            indices.iter().map(String::as_str),
        )?;
        let scope = Scope {
            parameters: parameters.clone(),
            bounds: bounds.clone(),
        };
        for b in bounds {
            env.application_well_formed(&scope, b)?;
        }
        for t in fields {
            env.well_formed(&scope, t)?;
            if !g.permissions.is_empty() {
                let ty = env.normalize(&scope, t)?;
                env.check_runtime_type(&ty)?;
            }
        }
    }
    for d in &g.structs {
        unique(
            "struct field",
            d.definition.fields.iter().map(|(n, _)| n.as_str()),
        )?;
    }
    for t in &g.traits {
        let scope = trait_scope(t);
        unique(
            "trait type parameter",
            scope.parameters.iter().map(|p| p.name.as_str()),
        )?;
        unique(
            "trait logical parameter",
            t.indices.iter().map(String::as_str),
        )?;
        unique(
            "associated declaration",
            t.associated.iter().map(|a| a.name.as_str()),
        )?;
        for a in &t.associated {
            unique(
                "associated logical parameter",
                t.indices.iter().chain(&a.indices).map(String::as_str),
            )?;
            for bound in &a.bounds {
                env.application_well_formed(&scope, bound)?;
            }
        }
        for b in &t.bounds {
            env.application_well_formed(&scope, b)?;
        }
    }
    Ok(env)
}

/// Check one implementation against its trait in the validated declaration
/// environment. The source selector can observe the concrete evidence used.
pub fn check_implementation(env: &mut Environment<'_>, d: &ImplDecl) -> Result<()> {
    if matches!(d.application.receiver, Ty::Param(_)) {
        return Err(format!(
            "{}: a general blanket implementation is not permitted",
            d.name
        ));
    }
    // a tuple's provided implementation can be of a trait of the base
    let t = env
        .program
        .interfaces()
        .find(|t| t.name == d.application.name)
        .ok_or_else(|| format!("{}: unknown trait {}", d.name, d.application.name))?;
    let scope = impl_scope(d);
    unique(
        "implementation type parameter",
        d.parameters.iter().map(|p| p.name.as_str()),
    )?;
    unique(
        "implementation logical parameter",
        d.indices.iter().map(String::as_str),
    )?;
    unique(
        "associated definition",
        d.associated.iter().map(|a| a.name.as_str()),
    )?;
    env.application_well_formed(&scope, &d.application)?;
    for b in &d.bounds {
        env.application_well_formed(&scope, b)?;
    }
    let mut subst = Substitution::default();
    subst
        .types
        .insert("Self".into(), d.application.receiver.clone());
    subst.types.extend(
        t.parameters
            .iter()
            .map(|p| p.name.clone())
            .zip(d.application.types.clone()),
    );
    subst
        .indices
        .extend(t.indices.iter().cloned().zip(d.application.indices.clone()));
    for b in &t.bounds {
        env.evidence(&scope, &subst.application(b))?;
    }
    if d.associated.len() != t.associated.len() {
        return Err(format!(
            "{}: associated definitions do not match the trait",
            d.name
        ));
    }
    for a in &t.associated {
        let value = d
            .associated
            .iter()
            .find(|v| v.name == a.name)
            .ok_or_else(|| format!("{}: missing associated definition {}", d.name, a.name))?;
        if value.indices.len() != a.indices.len() {
            return Err(format!(
                "{}::{}: wrong logical parameter count",
                d.name, a.name
            ));
        }
        unique(
            "associated logical parameter",
            d.indices.iter().chain(&value.indices).map(String::as_str),
        )?;
        env.well_formed(&scope, &value.value)?;
        if a.copy || a.discard {
            let c = env.classes(&scope, &value.value)?;
            if a.copy && !c.copy {
                return Err(format!("{}::{}: Copy is required", d.name, a.name));
            }
            if a.discard && !c.discard {
                return Err(format!("{}::{}: Discard is required", d.name, a.name));
            }
        }
        let own: Vec<_> = value.indices.iter().cloned().map(Term::Var).collect();
        let projection = Ty::Assoc(
            t.name.clone(),
            Box::new(d.application.receiver.clone()),
            d.application.types.clone(),
            d.application.indices.clone(),
            a.name.clone(),
            own.clone(),
        );
        let mut subst = subst.clone();
        subst.indices.extend(a.indices.iter().cloned().zip(own));
        for b in &a.bounds {
            let mut b = subst.application(b);
            b.receiver = replace_type(&b.receiver, &projection, &value.value);
            b.types = b
                .types
                .iter()
                .map(|t| replace_type(t, &projection, &value.value))
                .collect();
            // The tuple rule provides structural evidence for associated
            // permissions without a user dictionary (perm.fungible.builtin).
            if b.types.is_empty()
                && b.indices.is_empty()
                && env
                    .program
                    .interfaces()
                    .any(|t| t.name == b.name && t.fungible)
            {
                let mut pending = vec![b.receiver.clone()];
                while let Some(receiver) = pending.pop() {
                    match receiver {
                        Ty::Unit => {}
                        Ty::Apply(name, parts, indices)
                            if indices.is_empty()
                                && name == format!("source tuple {}", parts.len()) =>
                        {
                            pending.extend(parts)
                        }
                        other => {
                            b.receiver = other;
                            env.evidence(&scope, &b)?;
                        }
                    }
                }
            } else {
                env.evidence(&scope, &b)?;
            }
        }
    }
    Ok(())
}
pub(super) fn replace_type(t: &Ty, old: &Ty, new: &Ty) -> Ty {
    if t == old {
        return new.clone();
    }
    let f = |t: &Ty| replace_type(t, old, new);
    match t {
        Ty::Apply(n, ts, is) => Ty::Apply(n.clone(), ts.iter().map(f).collect(), is.clone()),
        Ty::Assoc(n, s, ts, is, m, js) => Ty::Assoc(
            n.clone(),
            Box::new(f(s)),
            ts.iter().map(f).collect(),
            is.clone(),
            m.clone(),
            js.clone(),
        ),
        Ty::Ptr(t) => Ty::Ptr(Box::new(f(t))),
        Ty::Array(t, n) => Ty::Array(Box::new(f(t)), Box::new(f(n))),
        Ty::Slice(t) => Ty::Slice(Box::new(f(t))),
        Ty::FnPtr(ps, r) => Ty::FnPtr(ps.iter().map(|(m, t)| (*m, f(t))).collect(), Box::new(f(r))),
        Ty::ExternFn(ps, r) => {
            Ty::ExternFn(ps.iter().map(|(m, t)| (*m, f(t))).collect(), Box::new(f(r)))
        }
        _ => t.clone(),
    }
}
