//! Objects that foreign code makes (`foreign.object.foreign`): no
//! declaration or body writes the type of one where a value stands
//! (`Program.foreignOk` in the model).

use super::check::Chk;
use super::error::{CoreError, Rule};
use super::functions::Functions;
use super::terms::mk;
use super::{FOREIGN_REST, FnResult, FnSig, LogicalTy, Mode, Program, StructDecl, Ty};
use proverb_store::terms::Store;

/// The names of the program's foreign objects.
struct Foreign<'p>(Vec<&'p str>);

impl Foreign<'_> {
    /// Every part of a type that is a value there has a known size: a
    /// foreign object stands only behind `&`, `&mut` and `Ptr`. `t` itself
    /// is not asked, since a place of it may be borrowed.
    fn parts_sized(&self, t: &Ty) -> bool {
        match t {
            Ty::Ptr { target } => self.parts_sized(target),
            Ty::Array { elem, .. } | Ty::Slice { elem } => self.sized(elem),
            Ty::Tuple { elems: ts, .. }
            | Ty::Named { args: ts, .. }
            | Ty::Assoc { args: ts, .. } => self.all_sized(ts),
            Ty::FnPtr { modes, params, ret } => {
                self.sized(ret)
                    && params.iter().enumerate().all(|(i, t)| match modes.get(i) {
                        Some(Mode::Shr | Mode::Mut) => self.parts_sized(t),
                        _ => self.sized(t),
                    })
            }
            Ty::ExternFn { params, ret } => self.sized(ret) && self.all_sized(params),
            Ty::Any { binders, body, .. } => {
                self.sized(body)
                    && binders
                        .iter()
                        .flat_map(|b| &b.0)
                        .all(|(_, args)| self.all_sized(args))
            }
            _ => true,
        }
    }

    /// The type of a value: of known size, as are its parts.
    fn sized(&self, t: &Ty) -> bool {
        !matches!(t, Ty::Named { name, .. } if self.0.contains(&name.as_str()))
            && self.parts_sized(t)
    }

    fn all_sized<'t>(&self, ts: impl IntoIterator<Item = &'t Ty>) -> bool {
        ts.into_iter().all(|t| self.sized(t))
    }

    /// The types of a signature are those of values and of borrowed places.
    fn signature(&self, sig: &FnSig) -> bool {
        sig.params.iter().all(|(_, (mode, t))| match mode {
            Mode::Val => self.sized(t),
            _ => self.parts_sized(t),
        }) && match &sig.ret {
            FnResult::Owned { ty } => self.sized(ty),
            FnResult::Places { components } => components.iter().all(|c| self.parts_sized(&c.1)),
        }
    }
}

/// A foreign object has logical fields alone, the last one for what the
/// others leave out, and no classes.
fn declared(nat: super::Tm, d: &StructDecl) -> bool {
    let rest = d.fields.last().is_some_and(|(x, t)| {
        x == FOREIGN_REST
            && matches!(t, Ty::Logical { ty: LogicalTy::Ty { r#type } } if *r#type == nat)
    });
    let classes = d.c_abi || d.plain || d.linear || d.copy || d.phantom;
    rest && d.type_params.is_empty()
        && d.fields.iter().all(|f| f.1.is_logical())
        && d.proofs.is_empty()
        && !classes
        && d.drop.is_none()
        && d.own.is_none()
        && d.sealed.is_none()
}

/// `foreign.object.foreign` for the whole program. One without a foreign
/// object, as most are, is not walked.
pub(super) fn check(st: &mut Store, p: &Program, functions: &Functions) -> Chk<()> {
    let foreign = Foreign(
        p.structs
            .iter()
            .filter(|d| d.foreign)
            .map(|d| d.name.as_str())
            .collect(),
    );
    if foreign.0.is_empty() {
        return Ok(());
    }
    let fail =
        |decl: &str, detail: &str| Err(CoreError::new(Rule::ForeignObject, detail).in_decl(decl));
    let nat = mk::c(st, "Nat", &[]);
    for d in p.structs.iter().filter(|d| d.foreign) {
        if !declared(nat, d) {
            return fail(&d.name, "the declaration is not that of a foreign object");
        }
    }
    let ok = |decl: &str, ok: bool| match ok {
        true => Ok(()),
        false => fail(decl, "a foreign object stands where a value does"),
    };
    for (name, sig) in functions.signatures() {
        ok(name, foreign.signature(sig))?;
    }
    for d in &p.structs {
        ok(&d.name, foreign.all_sized(d.fields.iter().map(|f| &f.1)))?;
    }
    for d in &p.enums {
        ok(
            &d.name,
            foreign.all_sized(d.variants.iter().flat_map(|v| &v.1)),
        )?;
    }
    for t in &p.traits {
        ok(&t.name, t.members.iter().all(|m| foreign.signature(&m.1)))?;
    }
    for i in &p.impls {
        let types = std::iter::once(&i.ty)
            .chain(&i.args)
            .chain(i.assoc_tys.iter().map(|a| &a.1));
        ok(&i.r#trait, foreign.all_sized(types))?;
    }
    for d in &p.statics {
        ok(&d.name, foreign.sized(&d.ty))?;
    }
    for (name, body) in functions.named_bodies() {
        let mut all = true;
        super::consts::written(body, &mut |w| {
            if let super::consts::Written::Ty(t) = w {
                all &= foreign.sized(t);
            }
        });
        ok(name, all)?;
    }
    Ok(())
}
