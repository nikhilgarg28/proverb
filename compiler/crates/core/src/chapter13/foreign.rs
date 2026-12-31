//! Objects that foreign code makes (`foreign.object.foreign`): no
//! declaration or body writes the type of one where a value stands
//! (`Program.foreignOk` in the model).

use super::check::Chk;
use super::consts::{Written, written};
use super::error::{CoreError, Rule};
use super::functions::Functions;
use super::lookup::declared as lookup;
use super::naming::Table;
use super::terms::mk;
use super::{
    FOREIGN_REST, FnResult, FnSig, LogicalTy, Mode, Program, Stmt, StructDecl, Ty, TyParam,
};
use proverb_store::terms::Store;

/// What stands only behind a borrow or a pointer in one declaration: the
/// program's foreign objects, and those of the declaration's type
/// parameters that may stand for one.
#[derive(Clone, Copy)]
pub(super) struct Foreign<'p> {
    program: &'p Program,
    scope: &'p [TyParam],
}

impl<'p> Foreign<'p> {
    pub fn of(program: &'p Program) -> Self {
        Foreign {
            program,
            scope: &[],
        }
    }

    fn within(self, scope: &'p [TyParam]) -> Self {
        Foreign { scope, ..self }
    }

    /// The type parameters of the struct or enum `name`.
    fn params(&self, name: &str) -> &'p [TyParam] {
        match lookup(&self.program.structs, name) {
            Some(d) => &d.type_params,
            None => lookup(&self.program.enums, name).map_or(&[], |d| &d.type_params),
        }
    }

    /// Every part of a type that is a value there has a known size. `t`
    /// itself is not asked, since a place of it may be borrowed.
    fn parts_sized(&self, t: &Ty) -> bool {
        match t {
            Ty::Ptr { target } => self.parts_sized(target),
            Ty::Array { elem, .. } | Ty::Slice { elem } => self.sized(elem),
            Ty::Named { name, args, .. } => {
                let params = self.params(name);
                let mut args = args.iter().enumerate();
                args.all(|(i, t)| self.argument(params, i, t))
            }
            Ty::Tuple { elems: ts, .. } | Ty::Assoc { args: ts, .. } => self.all_sized(ts),
            Ty::FnPtr { modes, params, ret } | Ty::ExternFn { modes, params, ret } => {
                self.sized(ret)
                    && params.iter().enumerate().all(|(i, t)| match modes.get(i) {
                        Some(Mode::Shr | Mode::Mut) => self.parts_sized(t),
                        _ => self.sized(t),
                    })
            }
            Ty::Any { binders, body, .. } => {
                self.sized(body)
                    && binders
                        .iter()
                        .flat_map(|b| &b.0)
                        .all(|b| b.types().all(|t| self.sized(t)))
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
            Ty::Named { name, .. } => {
                !lookup(&self.program.structs, name).is_some_and(|d| d.foreign)
            }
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
    fn sized_signature(self, sig: &'p FnSig) -> bool {
        let here = self.within(&sig.type_params);
        sig.params.iter().all(|(_, (mode, t))| match mode {
            Mode::Val => here.sized(t),
            _ => here.parts_sized(t),
        }) && match &sig.ret {
            FnResult::Owned { ty } => here.sized(ty),
            FnResult::Places { components, value } => {
                components.iter().all(|c| here.parts_sized(&c.1))
                    && value.iter().all(|t| here.sized(t))
            }
        }
    }
}

/// A foreign object has logical fields alone, the last one for what the
/// others leave out, and no classes.
fn declared(nat: super::Tm, d: &StructDecl) -> bool {
    let rest = d.fields.last().is_some_and(|(x, t)| {
        x == FOREIGN_REST
            && matches!(t, Ty::Logical { ty: LogicalTy::Ty { r#type }, .. } if *r#type == nat)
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

fn fail(decl: &str, detail: &str) -> Chk<()> {
    Err(CoreError::new(Rule::ForeignObject, detail).in_decl(decl))
}

fn ok(decl: &str, ok: bool) -> Chk<()> {
    match ok {
        true => Ok(()),
        false => fail(decl, "a foreign object stands where a value does"),
    }
}

impl<'p> Foreign<'p> {
    /// The declaration in a row of the tables of types, traits,
    /// implementations and statics.
    pub fn row(self, st: &mut Store, table: Table, i: usize) -> Chk<()> {
        let p = self.program;
        match table {
            Table::Struct => {
                let d = &p.structs[i];
                if d.foreign && !declared(mk::c(st, "Nat", &[]), d) {
                    return fail(&d.name, "the declaration is not that of a foreign object");
                }
                let here = self.within(&d.type_params);
                ok(&d.name, here.all_sized(d.fields.iter().map(|f| &f.1)))
            }
            Table::Enum => {
                let d = &p.enums[i];
                let payloads = d.variants.iter().flat_map(|v| &v.1);
                ok(&d.name, self.within(&d.type_params).all_sized(payloads))
            }
            Table::Static => match p.statics.get(i) {
                Some(d) => ok(&d.name, self.sized(&d.ty)),
                None => Ok(()),
            },
            Table::Trait => {
                let t = &p.traits[i];
                ok(
                    &t.name,
                    t.members.iter().all(|m| self.sized_signature(&m.1)),
                )
            }
            Table::Impl => {
                let i = &p.impls[i];
                let types = std::iter::once(&i.ty)
                    .chain(&i.args)
                    .chain(i.assoc_tys.iter().map(|a| &a.1));
                ok(&i.r#trait, self.within(&i.type_params).all_sized(types))
            }
            _ => Ok(()),
        }
    }

    pub fn signature(self, name: &str, sig: &'p FnSig) -> Chk<()> {
        ok(name, self.sized_signature(sig))
    }

    /// It reads the signatures of what the body calls, so it is asked again
    /// when one of them changes.
    pub fn body(
        self,
        functions: &Functions<'_>,
        name: &str,
        scope: &'p [TyParam],
        body: &Stmt,
    ) -> Chk<()> {
        let here = self.within(scope);
        let mut all = true;
        written(body, &mut |w| {
            all = all
                && match w {
                    Written::Argument(f, i, t) => {
                        here.argument(functions.get(f).map_or(&[], |f| &f.sig.type_params), i, t)
                    }
                    Written::Ty(t) => here.sized(t),
                    Written::Const(_) => true,
                }
        });
        ok(name, all)
    }
}

/// `foreign.object.foreign` for what the program declares after the checked
/// library `base` it extends, but for its bodies ([`Foreign::body`]).
pub(super) fn check(st: &mut Store, p: &Program, base: Option<&Program>) -> Chk<()> {
    let foreign = Foreign::of(p);
    super::consts::rows_after(p, base).try_for_each(|(table, i)| foreign.row(st, table, i))?;
    super::consts::signatures_after(p, base)
        .try_for_each(|(name, sig)| foreign.signature(name, sig))
}
