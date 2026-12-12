//! Validate signatures and implementation metadata before using any evidence.
use super::calls::{exact_signature, member_at, member_scope};
use super::environment::{Environment, Scope};
use super::substitute::Substitution;
use super::termination::replace_type;
use crate::syntax::*;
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
        ..Scope::default()
    }
}
pub fn impl_scope(d: &ImplDecl) -> Scope {
    Scope {
        parameters: d.parameters.clone(),
        bounds: d.bounds.clone(),
        equalities: d.equalities.clone(),
        ..Scope::default()
    }
}
fn signature(env: &mut Environment<'_>, scope: &Scope, f: &FnDecl) -> Result<()> {
    let names: Vec<_> = std::iter::once("result".to_string())
        .chain(f.lparams.clone())
        .chain(f.lresults.clone())
        .chain(f.params.iter().chain(&f.needs).map(|p| p.name.clone()))
        .chain(f.gives.iter().map(|(n, _)| n.clone()))
        .chain(
            f.params
                .iter()
                .chain(&f.needs)
                .map(|p| format!("final {}", p.name)),
        )
        .collect();
    unique("function binder", names.iter().map(String::as_str))?;
    for t in std::iter::once(&f.ret)
        .chain(f.params.iter().chain(&f.needs).map(|p| &p.ty))
        .chain(f.gives.iter().map(|(_, t)| t))
    {
        env.well_formed(scope, t)?;
    }
    Ok(())
}
fn member(env: &mut Environment<'_>, parent: &Scope, m: &GenericFnDecl) -> Result<()> {
    let scope = member_scope(parent, m);
    unique(
        "type parameter",
        scope.parameters.iter().map(|p| p.name.as_str()),
    )?;
    for b in &m.bounds {
        env.application_well_formed(&scope, b)?;
    }
    for (a, b) in &m.equalities {
        env.well_formed(&scope, a)?;
        env.well_formed(&scope, b)?;
    }
    signature(env, &scope, &m.definition)
}
/// Validate the resolved width without changing ordinary type identity.
fn target_width(t: &Ty) -> Result<()> {
    match t {
        Ty::TargetInt(w, _) if !matches!(w, 32 | 64) => {
            Err("unsupported resolved pointer width".into())
        }
        Ty::Apply(_, ts, _) => ts.iter().try_for_each(target_width),
        Ty::Assoc(_, receiver, ts, _, _, _) => {
            target_width(receiver)?;
            ts.iter().try_for_each(target_width)
        }
        Ty::Ptr(t) | Ty::Ref(_, _, t) | Ty::Array(t, _) | Ty::Slice(t) => target_width(t),
        Ty::FnPtr(ps, r) => {
            ps.iter().try_for_each(|(_, t)| target_width(t))?;
            target_width(r)
        }
        Ty::ExternFn(ps, r) => {
            ps.iter().try_for_each(target_width)?;
            target_width(r)
        }
        _ => Ok(()),
    }
}
pub(crate) fn target_widths(program: &Program) -> Result<()> {
    for f in &program.fns {
        target_width(&f.ret)?;
        for p in f.params.iter().chain(&f.needs) {
            target_width(&p.ty)?;
        }
        for (_, t) in &f.gives {
            target_width(t)?;
        }
    }
    for d in &program.structs {
        for (_, t) in &d.fields {
            target_width(t)?;
        }
    }
    for d in &program.enums {
        for (_, ts) in &d.variants {
            ts.iter().try_for_each(target_width)?;
        }
    }
    for d in &program.statics {
        target_width(&d.ty)?;
    }
    Ok(())
}
pub fn check(program: &Program) -> Result<()> {
    let mut env = check_declarations(program)?;
    for d in &program.generics.impls {
        check_implementation(&mut env, d)?;
    }
    Ok(())
}

/// [`check`] up to the implementations, which the caller checks with the
/// environment this gives, each by [`check_implementation`]: a caller that
/// has checked one before need not again.
pub fn check_declarations(program: &Program) -> Result<Environment<'_>> {
    target_widths(program)?;
    let g = &program.generics;
    unique(
        "function declaration",
        program
            .fns
            .iter()
            .map(|f| f.name.as_str())
            .chain(g.functions.iter().map(|f| f.definition.name.as_str())),
    )?;
    unique(
        "type declaration",
        program
            .structs
            .iter()
            .map(|d| d.name.as_str())
            .chain(program.enums.iter().map(|d| d.name.as_str()))
            .chain(g.structs.iter().map(|d| d.definition.name.as_str()))
            .chain(g.enums.iter().map(|d| d.definition.name.as_str()))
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
        if program.perms.iter().any(|(name, _)| *name == d.name) {
            return Err(format!("duplicate permission type declaration: {}", d.name));
        }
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
            ..Scope::default()
        };
        for bound in &d.bounds {
            env.application_well_formed(&scope, bound)?;
        }
    }
    if !g.permissions.is_empty() {
        let scope = Scope::default();
        for ty in program
            .structs
            .iter()
            .flat_map(|d| d.fields.iter().map(|(_, ty)| ty))
            .chain(
                program
                    .enums
                    .iter()
                    .flat_map(|d| d.variants.iter().flat_map(|(_, fields)| fields)),
            )
            .chain(program.statics.iter().map(|d| &d.ty))
        {
            let ty = env.normalize(&scope, ty)?;
            env.check_runtime_type(&ty)?;
        }
    }
    for f in &g.functions {
        member(&mut env, &Scope::default(), f)?;
    }
    let aggregates = g
        .structs
        .iter()
        .map(|d| {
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
        })
        .chain(g.enums.iter().map(|d| {
            (
                &d.parameters,
                &d.indices,
                &d.bounds,
                d.definition
                    .variants
                    .iter()
                    .flat_map(|(_, ts)| ts)
                    .collect(),
            )
        }));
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
            ..Scope::default()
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
    for d in &g.enums {
        unique(
            "enum variant",
            d.definition.variants.iter().map(|(n, _)| n.as_str()),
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
        unique(
            "trait member",
            t.members.iter().map(|m| m.definition.name.as_str()),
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
        for m in &t.members {
            member(&mut env, &scope, m)?;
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
    let t = env
        .program
        .generics
        .traits
        .iter()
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
    unique(
        "implementation member",
        d.members.iter().map(|m| m.definition.name.as_str()),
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
            env.evidence(&scope, &b)?;
        }
    }
    for m in &d.members {
        member(env, &scope, m)?;
        let expected = t
            .members
            .iter()
            .find(|e| e.definition.name == m.definition.name)
            .ok_or_else(|| format!("{}: unknown trait member {}", d.name, m.definition.name))?;
        exact_signature(env, &scope, &member_at(t, &d.application, expected), m)?;
        if m.definition.body.is_none() {
            return Err(format!(
                "{}: an implementation member needs a checked body",
                d.name
            ));
        }
    }
    for m in &t.members {
        if m.definition.body.is_none()
            && !d
                .members
                .iter()
                .any(|a| a.definition.name == m.definition.name)
        {
            return Err(format!(
                "{}: missing required member {}",
                d.name, m.definition.name
            ));
        }
    }
    Ok(())
}
