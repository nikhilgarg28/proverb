//! Objects that foreign code makes (`foreign.object.foreign`): no
//! declaration or body writes the type of one where a value stands
//! (`Program.foreignOk` in the model).

use super::check::Chk;
use super::consts::{Written, written};
use super::error::{CoreError, Rule};
use super::functions::Functions;
use super::terms::mk;
use super::{FOREIGN_REST, FnResult, FnSig, LogicalTy, Mode, Program, StructDecl, Ty, TyParam};
use crate::intern::FxMap;
use proverb_store::terms::Store;

/// What stands only behind a borrow or a pointer in one declaration: the
/// program's foreign objects, and those of the declaration's type
/// parameters that may stand for one.
#[derive(Clone, Copy)]
struct Foreign<'p> {
    objects: &'p [&'p str],
    /// The type parameters of the structs and enums that have such a one.
    generic: &'p FxMap<&'p str, &'p [TyParam]>,
    scope: &'p [TyParam],
}

impl<'p> Foreign<'p> {
    fn within(self, scope: &'p [TyParam]) -> Self {
        Foreign { scope, ..self }
    }

    /// Every part of a type that is a value there has a known size. `t`
    /// itself is not asked, since a place of it may be borrowed.
    fn parts_sized(&self, t: &Ty) -> bool {
        match t {
            Ty::Ptr { target } => self.parts_sized(target),
            Ty::Array { elem, .. } | Ty::Slice { elem } => self.sized(elem),
            Ty::Named { name, args, .. } => {
                let params = self.generic.get(name.as_str()).copied().unwrap_or(&[]);
                let mut args = args.iter().enumerate();
                args.all(|(i, t)| self.argument(params, i, t))
            }
            Ty::Tuple { elems: ts, .. } | Ty::Assoc { args: ts, .. } => self.all_sized(ts),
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

    /// The type argument `t` at the parameter `i` of `params`: any type at
    /// one that may stand for a foreign object, else of known size.
    fn argument(&self, params: &[TyParam], i: usize, t: &Ty) -> bool {
        match params.get(i) {
            Some(q) if q.maybe_foreign => self.parts_sized(t),
            _ => self.sized(t),
        }
    }

    /// The type of a value: of known size, as are its parts.
    fn sized(&self, t: &Ty) -> bool {
        let known = match t {
            Ty::Named { name, .. } => !self.objects.contains(&name.as_str()),
            Ty::Param { name } => !self
                .scope
                .iter()
                .any(|q| q.name == *name && q.maybe_foreign),
            _ => true,
        };
        known && self.parts_sized(t)
    }

    fn all_sized<'t>(&self, ts: impl IntoIterator<Item = &'t Ty>) -> bool {
        ts.into_iter().all(|t| self.sized(t))
    }

    /// The types of a signature are those of values and of borrowed places.
    fn signature(self, sig: &'p FnSig) -> bool {
        let here = self.within(&sig.type_params);
        sig.params.iter().all(|(_, (mode, t))| match mode {
            Mode::Val => here.sized(t),
            _ => here.parts_sized(t),
        }) && match &sig.ret {
            FnResult::Owned { ty } => here.sized(ty),
            FnResult::Places { components } => components.iter().all(|c| here.parts_sized(&c.1)),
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

/// `foreign.object.foreign` for the whole program. One with no foreign
/// object and no type parameter that may stand for one is not walked.
pub(super) fn check(st: &mut Store, p: &Program, functions: &Functions) -> Chk<()> {
    let objects = p.structs.iter().filter(|d| d.foreign);
    let objects: Vec<&str> = objects.map(|d| d.name.as_str()).collect();
    let stands = |ps: &[TyParam]| ps.iter().any(|q| q.maybe_foreign);
    let structs = p.structs.iter().map(|d| (d.name.as_str(), &d.type_params));
    let enums = p.enums.iter().map(|d| (d.name.as_str(), &d.type_params));
    let generic: FxMap<&str, &[TyParam]> = structs
        .chain(enums)
        .filter(|(_, ps)| stands(ps))
        .map(|(name, ps)| (name, ps.as_slice()))
        .collect();
    let mut signatures = functions.signatures();
    if objects.is_empty()
        && generic.is_empty()
        && !signatures.any(|(_, sig)| stands(&sig.type_params))
    {
        return Ok(());
    }
    let foreign = Foreign {
        objects: &objects,
        generic: &generic,
        scope: &[],
    };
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
        let here = foreign.within(&d.type_params);
        ok(&d.name, here.all_sized(d.fields.iter().map(|f| &f.1)))?;
    }
    for d in &p.enums {
        let here = foreign.within(&d.type_params);
        ok(
            &d.name,
            here.all_sized(d.variants.iter().flat_map(|v| &v.1)),
        )?;
    }
    for t in &p.traits {
        ok(&t.name, t.members.iter().all(|m| foreign.signature(&m.1)))?;
    }
    for i in &p.impls {
        let types = std::iter::once(&i.ty)
            .chain(&i.args)
            .chain(i.assoc_tys.iter().map(|a| &a.1));
        let here = foreign.within(&i.type_params);
        ok(&i.r#trait, here.all_sized(types))?;
    }
    for d in &p.statics {
        ok(&d.name, foreign.sized(&d.ty))?;
    }
    for (name, body) in functions.named_bodies() {
        let params = |f: &str| functions.get(f).map_or(&[][..], |f| &f.sig.type_params);
        let here = foreign.within(params(name));
        let mut all = true;
        written(body, &mut |w| {
            all &= match w {
                Written::Argument(f, i, t) => here.argument(params(f), i, t),
                Written::Ty(t) => here.sized(t),
                Written::Const(_) => true,
            }
        });
        ok(name, all)?;
    }
    Ok(())
}
