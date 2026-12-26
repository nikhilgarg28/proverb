//! The names a program binds, none of them one the checker keeps for its
//! own use (`core.syntax.functions`): `final x` in a `gives` block, and what
//! a field's type calls an earlier field.

use super::check::Chk;
use super::error::{CoreError, Rule};
use super::functions::Functions;
use super::kernel::is_reserved;
use super::{FnSig, Listed, LogicalTy, Program, Stmt, TyParam};

/// `Program.names`: refuses the first declaration that binds a kept name.
pub(super) fn none_reserved(functions: &Functions, p: &Program) -> Chk<()> {
    for (name, sig) in functions.signatures() {
        check(name, |f| signature(sig, f))?;
    }
    for (name, body) in functions.named_bodies() {
        check(name, |f| statement(body, f))?;
    }
    for d in &p.structs {
        check(&d.name, |f| {
            type_params(&d.type_params, f);
            typed(&d.indices, f);
        })?;
    }
    for d in &p.enums {
        check(&d.name, |f| type_params(&d.type_params, f))?;
    }
    for t in &p.traits {
        check(&t.name, |f| {
            t.params.iter().for_each(|x| f(x));
            typed(&t.indices, f);
            t.members.iter().for_each(|m| signature(&m.1, f));
        })?;
    }
    for i in &p.impls {
        check(&i.r#trait, |f| {
            type_params(&i.type_params, f);
            typed(&i.indices, f);
        })?;
    }
    Ok(())
}

fn check(decl: &str, names: impl FnOnce(&mut dyn FnMut(&str))) -> Chk<()> {
    let mut found = None;
    names(&mut |x| {
        if found.is_none() && is_reserved(x) {
            found = Some(x.to_owned());
        }
    });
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

/// `stmtNames`.
fn statement(mut s: &Stmt, f: &mut dyn FnMut(&str)) {
    loop {
        s = match s {
            Stmt::Var { x, rest, .. }
            | Stmt::LetE { x, rest, .. }
            | Stmt::Bind { x, rest, .. }
            | Stmt::Hold { x, rest, .. } => {
                f(x);
                rest
            }
            Stmt::Assign { rest, .. }
            | Stmt::Unpack { rest, .. }
            | Stmt::Destruct { rest, .. }
            | Stmt::Pack { rest, .. }
            | Stmt::EndE { rest, .. }
            | Stmt::Clear { rest, .. }
            | Stmt::Asm { rest, .. }
            | Stmt::EndAsm { rest, .. } => rest,
            Stmt::Address { q, h, rest, .. } => {
                f(q);
                f(h);
                rest
            }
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
            Stmt::Enter {
                v,
                key,
                facts,
                rest,
                ..
            } => {
                f(v);
                f(key);
                facts.iter().for_each(|x| f(x));
                rest
            }
            Stmt::Case { h, arms, .. } => {
                f(h);
                for (_, (binds, arm)) in arms {
                    binds.iter().flatten().for_each(|x| f(x));
                    statement(arm, f);
                }
                return;
            }
            Stmt::CasePlace { h, arms, .. } => {
                f(h);
                arms.iter().for_each(|(_, arm)| statement(arm, f));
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
                statement(body, f);
                rest
            }
            Stmt::Labels { points, rest } => {
                for (l, body) in points {
                    listed(&l.listed, f);
                    typed(&l.params, f);
                    statement(body, f);
                }
                rest
            }
            Stmt::Branch { h, taken, rest, .. } => {
                f(h);
                statement(taken, f);
                rest
            }
            Stmt::Goto { taken, .. } => taken,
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
                statement(body, f);
                rest
            }
            Stmt::OpenAny {
                types,
                logicals,
                body,
                ..
            } => {
                types.iter().chain(logicals).for_each(|x| f(x));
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
