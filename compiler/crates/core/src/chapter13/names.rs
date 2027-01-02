//! The names a program binds, none of them one the checker keeps for its
//! own use (`core.syntax.functions`): `final x` in a `gives` block, what
//! a field's type calls an earlier field, what belongs to a type parameter, and
//! the binders of a trait value type.

use super::check::Chk;
use super::error::{CoreError, Rule};
use super::functions::Functions;
use super::kernel::{belongs_to_type, is_reserved};
use super::{
    EnumDecl, FnSig, Impl, Listed, LogicalTy, Program, RVal, Stmt, StructDecl, TraitDecl, TyParam,
};

/// `Program.names`: refuses the first declaration that binds a kept name.
/// Those of a checked `library`, with which the program begins, are not
/// looked at again.
pub(super) fn none_reserved(
    functions: &Functions,
    p: &Program,
    library: Option<&Program>,
    threads: usize,
) -> Chk<()> {
    let known = |count: fn(&Program) -> usize| library.map_or(0, count);
    for (name, sig) in functions.signatures(known(|p| p.fns.len())) {
        function(name, sig)?;
    }
    let bodies: Vec<_> = (functions.named_bodies(library))
        .filter(|(_, body)| !body.inert())
        .collect();
    proverb_work::try_for_each_index(bodies.len(), threads, |i| {
        let (name, statements) = &bodies[i];
        body(name, &statements.read())
    })?;
    (p.structs.iter().skip(known(|p| p.structs.len()))).try_for_each(structure)?;
    (p.enums.iter().skip(known(|p| p.enums.len()))).try_for_each(enumeration)?;
    (p.traits.iter().skip(known(|p| p.traits.len()))).try_for_each(interface)?;
    (p.impls.iter().skip(known(|p| p.impls.len()))).try_for_each(implementation)
}

pub(super) fn function(name: &str, sig: &FnSig) -> Chk<()> {
    check(name, |f| signature(sig, f))
}

pub(super) fn body(name: &str, body: &Stmt) -> Chk<()> {
    let (mut of_type, mut of_value) = (None, None);
    statement(body, &mut |x, opened| {
        if opened && of_type.is_none() && (is_reserved(x) || belongs_to_type(x)) {
            of_type = Some(x.to_owned());
        }
        if !opened && of_value.is_none() && is_reserved(x) {
            of_value = Some(x.to_owned());
        }
    });
    none(name, of_type.or(of_value))
}

pub(super) fn structure(d: &StructDecl) -> Chk<()> {
    check(&d.name, |f| {
        type_params(&d.type_params, f);
        typed(&d.indices, f);
        d.fields.iter().for_each(|(x, _)| f(x));
    })
}

pub(super) fn enumeration(d: &EnumDecl) -> Chk<()> {
    check(&d.name, |f| type_params(&d.type_params, f))
}

pub(super) fn interface(t: &TraitDecl) -> Chk<()> {
    check(&t.name, |f| {
        t.params.iter().for_each(|x| f(x));
        typed(&t.indices, f);
        t.members.iter().for_each(|m| signature(&m.1, f));
        (t.assoc_params.iter().flat_map(|e| &e.1)).for_each(|q| f(&q.0));
    })
}

pub(super) fn implementation(i: &Impl) -> Chk<()> {
    check(&i.r#trait, |f| {
        type_params(&i.type_params, f);
        typed(&i.indices, f);
        (i.assoc_binders.iter().flat_map(|e| &e.1)).for_each(|x| f(x));
    })
}

fn check(decl: &str, names: impl FnOnce(&mut dyn FnMut(&str))) -> Chk<()> {
    let mut found = None;
    names(&mut |x| {
        if found.is_none() && (is_reserved(x) || belongs_to_type(x)) {
            found = Some(x.to_owned());
        }
    });
    none(decl, found)
}

fn none(decl: &str, found: Option<String>) -> Chk<()> {
    match found {
        None => Ok(()),
        Some(x) => Err(
            CoreError::new(Rule::SyntaxFunctions, format!("the name {x} is reserved"))
                .in_decl(decl),
        ),
    }
}

fn type_params(params: &[TyParam], f: &mut dyn FnMut(&str)) {
    params.iter().for_each(|q| f(&q.name));
}

fn typed(params: &[(String, LogicalTy)], f: &mut dyn FnMut(&str)) {
    params.iter().for_each(|q| f(&q.0));
}

fn listed(places: &[Listed], f: &mut dyn FnMut(&str)) {
    places.iter().for_each(|q| f(&q.var));
}

/// `sigNames`.
fn signature(sig: &FnSig, f: &mut dyn FnMut(&str)) {
    type_params(&sig.type_params, f);
    typed(&sig.generic, f);
    sig.params.iter().for_each(|q| f(&q.0));
    sig.needs.iter().for_each(|q| f(&q.name));
    f(&sig.result);
    typed(&sig.gives, f);
}

/// A name that the body binds to a value and that `is_type` says is one of a
/// type in scope, if there is one.
pub(super) fn of_a_type(body: &Stmt, is_type: impl Fn(&str) -> bool) -> Option<String> {
    let mut found = None;
    statement(body, &mut |x, opened| {
        if !opened && found.is_none() && is_type(x) {
            found = Some(x.to_owned());
        }
    });
    found
}

/// The names of the types that the body's `open`s bring.
pub(super) fn opened_types(body: &Stmt) -> Vec<String> {
    let mut found = vec![];
    statement(body, &mut |x, opened| {
        if opened {
            found.push(x.to_owned());
        }
    });
    found
}

/// `stmtNames`, with whether each name is of a type that an `open` brings.
fn statement(mut s: &Stmt, names: &mut dyn FnMut(&str, bool)) {
    loop {
        let f = &mut |x: &str| names(x, false);
        s = match s {
            Stmt::Var { x, rest, .. }
            | Stmt::LetE { x, rest, .. }
            | Stmt::Bind { x, rest, .. }
            | Stmt::Hold { x, rest, .. } => {
                f(x);
                rest
            }
            Stmt::Assign { r, rest, .. } => {
                if let RVal::Call { binds, .. } = r {
                    binds.iter().for_each(|x| f(x));
                }
                rest
            }
            Stmt::Unpack { rest, .. }
            | Stmt::Destruct { rest, .. }
            | Stmt::Pack { rest, .. }
            | Stmt::EndE { rest, .. }
            | Stmt::Clear { rest, .. } => rest,
            Stmt::Select { h, rest, .. } => {
                f(h);
                rest
            }
            Stmt::SelectVal { h, binds, rest, .. } => {
                f(h);
                binds.iter().for_each(|x| f(x));
                rest
            }
            Stmt::Release { binds, rest, .. } => {
                binds.iter().for_each(|x| f(x));
                rest
            }
            Stmt::HoldCall { x, binds, rest, .. } => {
                f(x);
                binds.iter().for_each(|x| f(x));
                rest
            }
            Stmt::Enter { v, binds, rest, .. } => {
                f(v);
                binds.iter().for_each(|x| f(x));
                rest
            }
            Stmt::Case { h, arms, .. } => {
                f(h);
                for (_, (binds, arm)) in arms {
                    binds.iter().flatten().for_each(|x| names(x, false));
                    statement(arm, names);
                }
                return;
            }
            Stmt::CasePlace { h, arms, .. } => {
                f(h);
                arms.iter().for_each(|(_, arm)| statement(arm, names));
                return;
            }
            Stmt::Join {
                listed: places,
                params,
                body,
                rest,
                ..
            } => {
                listed(places, f);
                typed(params, f);
                statement(body, names);
                rest
            }
            Stmt::Loop {
                listed: places,
                params,
                exit_listed,
                exit_params,
                body,
                rest,
                ..
            } => {
                listed(places, f);
                listed(exit_listed, f);
                typed(params, f);
                typed(exit_params, f);
                statement(body, names);
                rest
            }
            Stmt::OpenAny {
                types,
                logicals,
                body,
                ..
            } => {
                types.iter().for_each(|x| names(x, true));
                logicals.iter().for_each(|x| names(x, false));
                body
            }
            Stmt::Jump { .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::Ret { .. }
            | Stmt::RetPlaces { .. }
            | Stmt::Absurd { .. } => return,
        };
    }
}
