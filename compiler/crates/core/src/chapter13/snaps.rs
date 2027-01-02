//! The snapshot types of a program's structs, enums and unions
//! (`core.check.snapshot.inductive`): each an inductive type of the proof
//! kernel, with the definitions that read a struct's fields and do case
//! analysis (`Kernel.SnapDecl` in the Lean model).

use super::check::Chk;
use super::error::{CoreError, Rule};
use super::kernel::Kernel;
use super::lookup::declared;
use super::lower::{Memo, Scope, TypeDecls, lower_field_types, lower_ty_id};
use super::terms::{
    ShapeId as Shape, ShapeView, Terms, TmId as Tm, View, inst_names_shape, instantiate, map_free,
    mk, shift_at,
};
use super::{Definition, LogicalTy, Program};
use crate::layered::{Keyed, LayeredVec};
use crate::proof_kernel::{CheckedLogicEnv, Ctor, Inductive, stored};
use crate::shared::SharedTerm;
use proverb_store::terms::{Id, Store, Sym};
use serde::{Deserialize, Serialize};

mod complete;
pub use complete::{complete, derive, groups, template, with_snapshots};

/// The snapshot type of a struct, enum or union: an inductive type with one
/// constructor per variant, and one for a struct, which takes the snapshot of
/// each field. Its parameters are the logical variables of the declaration's
/// type and logical parameters that a field's snapshot type mentions, in the
/// order of the declaration's scope.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapDecl {
    pub name: String,
    pub params: Vec<(String, LogicalTy)>,
    pub is_struct: bool,
    /// Each variant with the record shape of its fields, over the parameters
    /// by name; a struct's one is `mk`.
    pub variants: Vec<(String, Shape)>,
    /// The declarations that contain each other, this one among them, in the
    /// order of their names (`types.group`); none for one that is alone.
    /// Their snapshot types are declared together.
    #[serde(default, skip_serializing_if = "super::terms::omit_empty")]
    pub group: Vec<String>,
    /// Whether a field's type mentions the type itself or one of its group.
    pub recursive: bool,
    /// The universe that the fields need at ordinary type arguments: 2 where
    /// one holds a record of typed memory, itself or through other
    /// declarations, and else 1. At other arguments the type is in the
    /// largest universe among this one and theirs ([`Self::level_at`]).
    pub level: u32,
}

/// The kernel's name of the snapshot type of the struct, enum or union
/// `name`. No name a program declares has a dot or a `#` in its last part, so
/// neither this nor a name made from it is one.
pub fn type_name(name: &str) -> String {
    format!("{name}.snap")
}

/// The struct, enum or union that the kernel constant `c` is the snapshot
/// type of, or belongs to the snapshot type of.
pub fn owner(c: &str) -> Option<&str> {
    let (name, rest) = c.split_once(".snap")?;
    (rest.is_empty() || rest.starts_with('.')).then_some(name)
}

/// The declaration whose snapshot type the kernel names `c`.
pub fn declared_as<'a>(snaps: &'a LayeredVec<SnapDecl>, c: &str) -> Option<&'a SnapDecl> {
    declared(snaps, owner(c).filter(|name| type_name(name) == c)?)
}

/// The kernel's name of the definition that reads the field `f` of the
/// struct `name`.
pub fn get_name(name: &str, f: &str) -> String {
    format!("{name}.snap.get#{f}")
}

/// The names of the fields of a struct's or a tuple's shape, in order, where
/// `snaps` has the struct's snapshot type.
pub fn field_names(snaps: &LayeredVec<SnapDecl>, st: &Store, s: Shape) -> Option<Vec<Sym>> {
    let record = match st.shape_view(s) {
        ShapeView::Named { name, .. } => {
            let name = st.name(name);
            let d = declared(snaps, name)?;
            d.is_struct.then(|| d.variants[0].1)?
        }
        _ => s,
    };
    match st.shape_view(record) {
        ShapeView::Record { fields, .. } => {
            Some(st.parts_items(fields).into_iter().map(|e| e.0).collect())
        }
        _ => None,
    }
}

/// The place of the field `f` among them.
pub fn field_index(snaps: &LayeredVec<SnapDecl>, st: &Store, s: Shape, f: Sym) -> Option<usize> {
    field_names(snaps, st, s)?.iter().position(|g| *g == f)
}

/// A snapshot type's inductive declaration with the parts its definitions
/// are made of ([`SnapDecl::inductive`]).
pub struct Declared {
    pub inductive: Inductive,
    /// The parameters' types, each under those before it.
    params: Vec<Tm>,
    /// The types of each variant's fields, each under the parameters and the
    /// fields before it, and the universe it is in: 0 for a proof.
    fields: Vec<Vec<(Tm, u32)>>,
}

impl SnapDecl {
    pub fn type_name(&self) -> String {
        type_name(&self.name)
    }

    /// The names of the declarations that this one is declared with, itself
    /// among them.
    pub fn members(&self) -> &[String] {
        match self.group.is_empty() {
            true => std::slice::from_ref(&self.name),
            false => &self.group,
        }
    }

    /// The kernel's name of a variant's constructor.
    pub fn ctor(&self, v: &str) -> String {
        match self.is_struct {
            true => format!("{}.snap.mk", self.name),
            false => format!("{}.snap.mk#{v}", self.name),
        }
    }

    /// The names of the fields of variant `i`, in order.
    pub fn fields_at(&self, st: &Store, i: usize) -> Vec<Sym> {
        self.fields(st, i).into_iter().map(|e| e.0).collect()
    }

    /// The place of the field that the kernel constant `c` reads
    /// ([`get_name`]); `None` when it reads none of this type.
    pub fn read_by(&self, st: &Store, c: &str) -> Option<usize> {
        let f = c.strip_prefix(&self.name)?.strip_prefix(".snap.get#")?;
        let fields = self.fields(st, 0);
        fields.iter().position(|(g, _)| st.name(*g) == f)
    }

    /// Whether the kernel constant `c` is case analysis on this type by a
    /// definition ([`Self::cases`]).
    pub fn cases_by(&self, c: &str) -> bool {
        self.recursive
            && Eliminator::read(c).is_some_and(|(ty, by)| {
                by == Eliminator::Cases && owner(c) == Some(&self.name) && ty.ends_with(".snap")
            })
    }

    /// The names of the definitions that come with it ([`Self::cases_defs`],
    /// [`Self::get_defs`]).
    pub fn definition_names(&self, st: &Store) -> Vec<String> {
        let mut out = vec![];
        if self.recursive {
            let ty = self.type_name();
            out.extend([true, false].map(|prop| Eliminator::Cases.name(&ty, prop)));
        }
        if self.is_struct {
            let fields = self.fields_at(st, 0).into_iter();
            out.extend(fields.map(|f| get_name(&self.name, st.name(f))));
        }
        out
    }

    /// Snapshot parameters are the used part of the declaration's scope.
    /// Keep its level indices, including gaps left by unused parameters.
    pub(super) fn level_slots(&self, st: &Store) -> Vec<(usize, u32)> {
        self.params
            .iter()
            .enumerate()
            .filter_map(|(i, (_, a))| {
                let LogicalTy::Ty { r#type } = a else {
                    return None;
                };
                let View::Sort { u } = st.tm_view(*r#type) else {
                    return None;
                };
                let [0, j, 0] = st.level_parts(u)? else {
                    return None;
                };
                Some((i, *j))
            })
            .collect()
    }

    /// The universe of the type at arguments whose universes are `us`.
    pub(super) fn level_at(
        &self,
        st: &mut Store,
        us: impl IntoIterator<Item = u32>,
    ) -> Result<u32, String> {
        us.into_iter()
            .try_fold(self.level, |u, v| st.level_max(u, v))
    }

    fn levels(&self, st: &mut Store) -> Vec<u32> {
        let n = self
            .level_slots(st)
            .iter()
            .map(|(_, j)| j + 1)
            .max()
            .unwrap_or(0);
        (0..n)
            .map(|i| st.level_param(i).expect("snapshot level"))
            .collect()
    }

    fn constant(&self, st: &mut Store, name: &str) -> Tm {
        let us = self.levels(st);
        mk::c(st, name, &us)
    }

    /// Case analysis into `Sort u`: the recursor, and for a type that
    /// mentions itself or one of its group, whose recursor also takes what is
    /// known of its parts, a definition by it. `us` are the type's own levels.
    pub fn cases(&self, st: &mut Store, u: u32, us: &[u32]) -> Tm {
        match self.recursive {
            true => Eliminator::Cases.at(st, &self.type_name(), us, u),
            false => Eliminator::Recursor.at(st, &self.type_name(), us, u),
        }
    }

    /// The record shape of each variant's fields at arguments for the
    /// parameters.
    pub fn variants_at(&self, st: &mut Store, args: &[Tm]) -> Vec<(Sym, Shape)> {
        let names: Vec<(Sym, Tm)> = (self.params.iter())
            .zip(args)
            .map(|((x, _), t)| (st.sym(x), *t))
            .collect();
        (self.variants.iter())
            .map(|(v, fields)| (st.sym(v), inst_names_shape(st, *fields, &names)))
            .collect()
    }

    /// Specialize the declaration's levels before inserting the caller's
    /// terms, whose own level parameters must remain untouched.
    pub fn record_at(
        &self,
        k: &Kernel<'_>,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        args: &[Tm],
    ) -> Option<Shape> {
        if !self.is_struct || args.len() != self.params.len() {
            return None;
        }
        let mut us = vec![];
        for (i, j) in self.level_slots(st) {
            us.resize(us.len().max(j as usize + 1), 1);
            us[j as usize] = k.sort_of(st, l, &args[i])?;
        }
        let raw = mk::shape_ty(st, self.variants.first()?.1);
        let at = super::levels::instantiate(st, raw, &us)?;
        let View::ShapeTy { s } = st.tm_view(at) else {
            return None;
        };
        let names: Vec<_> = self
            .params
            .iter()
            .zip(args)
            .map(|((x, _), a)| (st.sym(x), *a))
            .collect();
        Some(inst_names_shape(st, s, &names))
    }

    /// The fields of variant `i`, over the parameters by name.
    fn fields(&self, st: &Store, i: usize) -> Vec<(Sym, Shape)> {
        match st.shape_view(self.variants[i].1) {
            ShapeView::Record { fields, .. } => st.parts_items(fields),
            _ => unreachable!("a variant's fields are a record's"),
        }
    }

    /// The inductive type of the declaration, admitted after the definition
    /// `after` (`SnapDecl.inductiveOf`).
    pub fn inductive(
        &self,
        st: &mut Store,
        types: TypeDecls<'_>,
        after: Option<String>,
    ) -> Result<Declared, String> {
        let names: Vec<String> = self.params.iter().map(|(x, _)| x.clone()).collect();
        let mut params = Vec::with_capacity(names.len());
        for (i, (x, a)) in self.params.iter().enumerate() {
            let scope = Scope {
                types,
                l: &self.params[..i],
                names: &names[..i],
                vars: None,
                readers: names[..i].len(),
                opened: &[],
            };
            let t = lower_ty_id(st, &scope, &mut Memo::default(), a).map_err(|_| {
                format!(
                    "the parameter {x} of the snapshot type of {} has no type in the logic",
                    self.name
                )
            })?;
            params.push(Tm::from(t));
        }
        let scope = Scope {
            types,
            l: &self.params,
            names: &names,
            vars: None,
            readers: names.len(),
            opened: &[],
        };
        let memo = &mut Memo::default();
        let (mut fields, mut ctors) = (vec![], vec![]);
        for (i, (v, _)) in self.variants.iter().enumerate() {
            let parts = self.fields(st, i);
            let ts = lower_field_types(st, &scope, memo, &parts)?;
            let mut ty = self.applied(st, ts.len() as u32);
            for &(t, _) in ts.iter().rev() {
                ty = mk::pi(st, t, ty);
            }
            let r#type = close(st, mk::pi, &params, ty);
            ctors.push(Ctor {
                name: self.ctor(v),
                r#type: shared(st, r#type),
            });
            fields.push(ts);
        }
        let us = self.levels(st);
        let level = fields
            .iter()
            .flatten()
            .try_fold(1, |u, &(_, v)| st.level_max(u, v))?;
        let level = us.into_iter().try_fold(level, |u, v| st.level_max(u, v))?;
        let sort = mk::sort(st, level);
        let r#type = close(st, mk::pi, &params, sort);
        Ok(Declared {
            inductive: Inductive {
                level_params: self.levels(st).len() as u32,
                group: self.group.iter().map(|n| type_name(n)).collect(),
                name: self.type_name(),
                params: params.len() as u32,
                r#type: shared(st, r#type),
                ctors,
                after,
            },
            params,
            fields,
        })
    }

    /// The type at its parameters, which are `k` binders out.
    fn applied(&self, st: &mut Store, k: u32) -> Tm {
        let head = self.constant(st, &self.type_name());
        let ps = bounds(st, self.params.len() as u32, k);
        mk::apps(st, head, ps)
    }

    /// The definitions of case analysis on a type that mentions itself or one
    /// of its group, into `Prop` and into any `Sort u` above it, from the type
    /// of its recursor at each; none for another type (`SnapDecl.casesDef`).
    pub fn cases_defs(
        &self,
        st: &mut Store,
        d: &Declared,
        recursor: impl FnMut(&mut Store, u32) -> Result<Tm, String>,
    ) -> Result<Vec<Definition>, String> {
        if !self.recursive {
            return Ok(vec![]);
        }
        let ctors = self.variants.iter().zip(&d.fields);
        let ctors = ctors.map(|((v, _), ts)| (self.ctor(v), ts.iter().map(|(t, _)| *t).collect()));
        let of = Cases {
            name: self.type_name(),
            levels: self.levels(st),
            params: d.params.clone(),
            ctors: ctors.collect(),
        };
        of.definitions(st, Eliminator::Cases, recursor)
    }

    /// The definitions that read a struct's fields; none for an enum or
    /// union. The type of a field that names those before it is read at
    /// those fields of the value (`SnapDecl.getDefs`).
    pub fn get_defs(&self, st: &mut Store, d: &Declared) -> Vec<Definition> {
        let ([ts], true) = (&d.fields[..], self.is_struct) else {
            return vec![];
        };
        let n = d.params.len() as u32;
        let m = ts.len() as u32;
        let names: Vec<String> = (self.fields(st, 0).iter())
            .map(|(f, _)| get_name(&self.name, st.name(*f)))
            .collect();
        let domain = self.applied(st, 0);
        let mut out = Vec::with_capacity(ts.len());
        for (i, &(t, u)) in ts.iter().enumerate() {
            // the field's type at a value one binder in from the parameters
            let at = map_free(st, t, 0, &mut |st, j, depth| {
                let Some(before) = (i as u32).checked_sub(1 + j) else {
                    return mk::bound(st, j - i as u32 + 1 + depth);
                };
                let get = self.constant(st, &names[before as usize]);
                let mut args = bounds(st, n, 1 + depth);
                args.push(mk::bound(st, depth));
                mk::apps(st, get, args)
            });
            let ty = mk::pi(st, domain, at);
            let r#type = close(st, mk::pi, &d.params, ty);
            // `fun p.. x => cases p.. (fun x => T) (fun y.. => y_i) x`
            let mut arm = mk::bound(st, m - 1 - i as u32);
            for (j, &(t, _)) in ts.iter().enumerate().rev() {
                let t = shift_at(st, t, 1, j as u32);
                arm = mk::lam(st, t, arm);
            }
            let family = {
                let domain = self.applied(st, 1);
                let to = shift_at(st, at, 1, 1);
                mk::lam(st, domain, to)
            };
            let mut args = bounds(st, n, 1);
            args.extend([family, arm, mk::bound(st, 0)]);
            let us = self.levels(st);
            let cases = self.cases(st, u, &us);
            let body = mk::apps(st, cases, args);
            let body = mk::lam(st, domain, body);
            let value = close(st, mk::lam, &d.params, body);
            out.push(definition(
                st,
                d.inductive.level_params,
                names[i].clone(),
                r#type,
                value,
            ));
        }
        out
    }
}

/// Case analysis on an inductive type as a definition by its recursor.
struct Cases {
    /// The type.
    name: String,
    /// Its level parameters, as levels.
    levels: Vec<u32>,
    /// The parameters' types, each under those before it.
    params: Vec<Tm>,
    /// Each constructor and the types of its fields, each under the parameters
    /// and the fields before it.
    ctors: Vec<(String, Vec<Tm>)>,
}

impl Cases {
    /// `by`, into `Prop` and into any `Sort u` above it, from the type of the
    /// recursor at each.
    fn definitions(
        &self,
        st: &mut Store,
        by: Eliminator,
        mut recursor: impl FnMut(&mut Store, u32) -> Result<Tm, String>,
    ) -> Result<Vec<Definition>, String> {
        let above = st.level_param(self.levels.len() as u32)?;
        [0, above]
            .into_iter()
            .map(|u| {
                let rec = recursor(st, u)?;
                self.definition(st, by, u, rec)
            })
            .collect()
    }

    /// The type at its parameters, which are `k` binders out.
    fn applied(&self, st: &mut Store, k: u32) -> Tm {
        let head = mk::c(st, &self.name, &self.levels);
        let ps = bounds(st, self.params.len() as u32, k);
        mk::apps(st, head, ps)
    }

    /// Case analysis `by` a definition into `Sort u`, from the type `rec` of the recursor at
    /// that universe. The recursor has a motive for each type of the group
    /// and one for each type their fields nest them in, then a case for each
    /// constructor of those, which also takes what the motives give for the
    /// parts. Here the motives of other types are trivial, and of what is known
    /// of the parts only an induction uses that of a field of the type itself.
    fn definition(
        &self,
        st: &mut Store,
        by: Eliminator,
        u: u32,
        rec: Tm,
    ) -> Result<Definition, String> {
        let n = self.params.len() as u32;
        let arms = self.ctors.len() as u32;
        // the parameters, the motive, the arms, the value
        let mut binders = vec![];
        let domain = self.applied(st, 0);
        let sort = mk::sort(st, u);
        binders.push(mk::pi(st, domain, sort));
        // whether the case `i` has a hypothesis for its field `j`
        let own_field = |st: &mut Store, i: u32, j: u32| {
            let of = self.applied(st, j);
            by.hypotheses() && self.ctors[i as usize].1[j as usize] == of
        };
        for (i, (ctor, ts)) in self.ctors.iter().enumerate() {
            let (i, m) = (i as u32, ts.len() as u32);
            // under the parameters, the motive and the arms before this one
            let ctor = mk::c(st, ctor, &self.levels);
            let mut args = bounds(st, n, i + 1 + m);
            args.extend(bounds(st, m, 0));
            let made = mk::apps(st, ctor, args);
            let motive = mk::bound(st, i + m);
            let mut ty = mk::app(st, motive, made);
            for j in (0..m).rev() {
                if !own_field(st, i, j) {
                    continue;
                }
                let field = mk::bound(st, m - 1 - j);
                let known = mk::app(st, motive, field);
                // under a binder that nothing names
                let to = shift_at(st, ty, 1, 0);
                ty = mk::pi(st, known, to);
            }
            for (j, &t) in ts.iter().enumerate().rev() {
                let t = shift_at(st, t, i + 1, j as u32);
                ty = mk::pi(st, t, ty);
            }
            binders.push(ty);
        }
        let depth = arms + 2;
        binders.push(self.applied(st, arms + 1));

        let (trivial, star) = match u {
            0 => (mk::c(st, "True", &[]), mk::c(st, "True.intro", &[])),
            _ => (mk::c(st, "PUnit", &[u]), mk::c(st, "PUnit.unit", &[u])),
        };
        let mut ty = rec;
        for p in bounds(st, n, depth) {
            let View::Pi { body, .. } = st.tm_view(ty) else {
                return Err("the recursor has too few parameters".into());
            };
            ty = instantiate(st, body, p);
        }
        let major = self.applied(st, depth);
        let mut args = vec![];
        let mut own = self.ctors.iter().map(|(_, ts)| ts).zip(0..);
        while let View::Pi { domain, body } = st.tm_view(ty) {
            // past the cases comes the value
            if domain == major {
                break;
            }
            let (ds, end) = domains(st, domain);
            let arg = if matches!(st.tm_view(end), View::Sort { .. }) {
                match ds[..] {
                    [t] if t == major => mk::bound(st, arms + 1),
                    [t] => mk::lam(st, t, trivial),
                    _ => return Err("a motive that takes other than one value".into()),
                }
            } else {
                let k = ds.len() as u32;
                // a case that gives the motive of the type is one of its own
                let motive = mk::bound(st, arms + 1 + k);
                let body = if mk::spine(st, end).0 == motive {
                    let (ts, i) = own.next().ok_or("the recursor has too many cases")?;
                    let arm = mk::bound(st, arms - i + k);
                    let mut ys = bounds(st, ts.len() as u32, k - ts.len() as u32);
                    for (j, d) in (0..k).zip(&ds).skip(ts.len()) {
                        // the motive under the binders before this one
                        let motive = mk::bound(st, arms + 1 + j);
                        if by.hypotheses() && mk::spine(st, *d).0 == motive {
                            ys.push(mk::bound(st, k - 1 - j));
                        }
                    }
                    mk::apps(st, arm, ys)
                } else {
                    star
                };
                close(st, mk::lam, &ds, body)
            };
            args.push(arg);
            ty = instantiate(st, body, arg);
        }

        let motive = mk::bound(st, arms + 1);
        let value = mk::bound(st, 0);
        let to = mk::app(st, motive, value);
        let to = close(st, mk::pi, &binders, to);
        let r#type = close(st, mk::pi, &self.params, to);
        let head = Eliminator::Recursor.at(st, &self.name, &self.levels, u);
        let mut all = bounds(st, n, depth);
        all.extend(args);
        all.push(value);
        let body = mk::apps(st, head, all);
        let body = close(st, mk::lam, &binders, body);
        let value = close(st, mk::lam, &self.params, body);
        let (name, levels) = by.constant(&self.name, &self.levels, u);
        Ok(definition(st, levels.len() as u32, name, r#type, value))
    }
}

/// The prelude's `Variant.check T tag fields pick A no i f b`, which a derived
/// comparison is written with: whether `b` has the constructor numbered `i`,
/// and `f` holds of its fields. Opened with its `tag` and `pick` at a known
/// `b`, it is the answer.
pub const CHECK: &str = "Variant.check";

/// The places of `tag` and `pick` in a use of [`CHECK`].
pub const CHECK_READS: [usize; 2] = [1, 3];

/// The ways to take a value of an inductive type `T` apart: each a constant
/// that takes the parameters, a motive, a case for each constructor and the
/// value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Eliminator {
    /// `T.rec`, where it has one motive. A case has an induction hypothesis
    /// for each field of the type itself.
    Recursor,
    /// `T.induct#0` into `Prop` and `T.induct#1` into any `Sort u` above it,
    /// the same as definitions by a recursor that has more motives.
    Induction,
    /// `T.cases#0` and `T.cases#1`, definitions whose cases have no
    /// hypotheses.
    Cases,
}

impl Eliminator {
    /// The type that the constant `c` takes apart, and how.
    pub fn read(c: &str) -> Option<(&str, Eliminator)> {
        let by = |suffix, by| c.strip_suffix(suffix).map(|ty| (ty, by));
        // A program can't write these names, not even as a variant's.
        by(".rec", Eliminator::Recursor)
            .or_else(|| by(".cases#1", Eliminator::Cases))
            .or_else(|| by(".cases#0", Eliminator::Cases))
            .or_else(|| by(".induct#1", Eliminator::Induction))
            .or_else(|| by(".induct#0", Eliminator::Induction))
    }

    /// Its name for the type `ty`, at the levels `us`, into `Sort u`, and its
    /// levels there. A level parameter stands for a level above `Prop`, so a
    /// definition into `Prop` is one of its own and has no level for it.
    pub fn constant(self, ty: &str, us: &[u32], u: u32) -> (String, Vec<u32>) {
        let name = self.name(ty, u == 0);
        let mut levels = us.to_vec();
        if self.has_level(&name) {
            levels.push(u);
        }
        (name, levels)
    }

    /// The name of its constant for the type `ty`, into `Prop` or above it.
    pub fn name(self, ty: &str, prop: bool) -> String {
        let above = u32::from(!prop);
        match self {
            Eliminator::Recursor => format!("{ty}.rec"),
            Eliminator::Induction => format!("{ty}.induct#{above}"),
            Eliminator::Cases => format!("{ty}.cases#{above}"),
        }
    }

    pub fn at(self, st: &mut Store, ty: &str, us: &[u32], u: u32) -> Tm {
        let (name, levels) = self.constant(ty, us, u);
        mk::c(st, &name, &levels)
    }

    /// Whether its constant `c` has the level it goes into as its last.
    pub fn has_level(self, c: &str) -> bool {
        !self.defined() || !c.ends_with("#0")
    }

    /// The type's own levels, of the `levels` that its constant `c` has, and
    /// the `u` of the `Sort u` that `c` goes into there.
    pub fn split_levels<'l>(self, c: &str, levels: &'l [u32]) -> Option<(&'l [u32], u32)> {
        match self.has_level(c) {
            true => levels.split_last().map(|(&u, own)| (own, u)),
            false => Some((levels, 0)),
        }
    }

    /// Whether a case has induction hypotheses.
    pub fn hypotheses(self) -> bool {
        self != Eliminator::Cases
    }

    /// Whether it is a definition.
    pub fn defined(self) -> bool {
        self != Eliminator::Recursor
    }

    /// Case analysis on the inductive type `i` that uses no hypothesis.
    pub fn for_cases(types: TypeDecls<'_>, i: &Inductive) -> Eliminator {
        let snap = owner(&i.name).and_then(|name| types.snap(name));
        match snap.map_or_else(|| has_more_motives(i), |d| d.recursive) {
            true => Eliminator::Cases,
            false => Eliminator::Recursor,
        }
    }
}

/// The inductive type that the constant `c` takes a value of apart.
pub fn eliminates(c: &str) -> Option<&str> {
    Eliminator::read(c).map(|(ty, _)| ty)
}

/// Whether the recursor of `i` has a motive for more than this type: it is
/// declared together with others, or a field has it inside another type.
pub fn has_more_motives(i: &Inductive) -> bool {
    let inside = |st: &Store, t: Id| {
        let (fields, _) = domains(st, Tm(t));
        fields.iter().any(|&f| {
            let head = mk::spine(st, f).0;
            let itself =
                matches!(st.tm_view(head), View::Const { name, .. } if st.name(name) == i.name);
            !itself && super::terms::names_constant(st, f, &i.name)
        })
    };
    i.group.len() > 1 || (i.ctors.iter()).any(|c| c.r#type.read(inside) == Some(true))
}

/// Case analysis on the logical type `i`, whose recursor has a motive for more
/// than one type ([`has_more_motives`]), from the type of its recursor
/// at each universe (`core.decl.inductive.cases`).
pub fn logical_cases(
    st: &mut Store,
    i: &Inductive,
    mut recursor: impl FnMut(&mut Store, u32) -> Result<Tm, String>,
) -> Result<Vec<Definition>, String> {
    let n = i.params as usize;
    let mut of = Cases {
        name: i.name.clone(),
        levels: (0..i.level_params)
            .map(|j| st.level_param(j))
            .collect::<Result<_, _>>()?,
        params: vec![],
        ctors: vec![],
    };
    for ctor in &i.ctors {
        let ty = ctor.r#type.intern(st).map(Tm)?;
        let (mut fields, _) = domains(st, ty);
        let rest = fields.split_off(n.min(fields.len()));
        of.params = fields;
        of.ctors.push((ctor.name.clone(), rest));
    }
    let mut out = of.definitions(st, Eliminator::Cases, &mut recursor)?;
    out.extend(of.definitions(st, Eliminator::Induction, &mut recursor)?);
    Ok(out)
}

/// Whether a constructor's field mentions the type `i` itself or one of its
/// group.
pub fn mentions_group(i: &Inductive) -> bool {
    let types = match i.group.is_empty() {
        true => std::slice::from_ref(&i.name),
        false => &i.group,
    };
    let in_field = |st: &Store, t: Id| {
        let (fields, _) = domains(st, Tm(t));
        (fields.iter()).any(|&f| types.iter().any(|n| super::terms::names_constant(st, f, n)))
    };
    (i.ctors.iter()).any(|c| c.r#type.read(in_field) == Some(true))
}

/// The type of the recursor `rec` at the universe `u`, as `env` has it, over
/// the level parameters of its type and one more, which `u` may be.
pub fn recursor_type(
    st: &mut Store,
    env: &mut CheckedLogicEnv,
    rec: &str,
    u: u32,
) -> Result<Tm, String> {
    let u = crate::proof_kernel::Level::read(st, u);
    let ty = env.with_store(st, |env| env.recursor_type(rec, u))?;
    stored::intern(st, &ty).map(super::terms::TmId)
}

/// Checks the snapshot types of `p` at the positions `rows`, the logic
/// admitted in `k`: each is what its declaration says it is, at the
/// parameters and with the snapshot types that `p` has for its fields, and
/// the kernel's declarations of it are made from it
/// (`core.check.snapshot.inductive`). The parameters need no more: at any
/// that hold every variable the fields mention, the type is well formed. A
/// declaration without a snapshot type is sound too, since a value of it is
/// then one that proofs say nothing about.
pub(super) fn checked(
    k: &Kernel<'_>,
    st: &mut Store,
    p: &Program,
    mut rows: std::ops::Range<usize>,
) -> Chk<()> {
    rows.try_for_each(|i| row_ok(k, st, p, i))
}

/// [`checked`] of the snapshot type at the position `i`.
pub(super) fn row_ok(k: &Kernel<'_>, st: &mut Store, p: &Program, i: usize) -> Chk<()> {
    let types = Kernel::of_types(p);
    let d = &p.snaps[i];
    let wrong = |what: &str| {
        let why = format!("the snapshot type of `{}` {what}", d.name);
        CoreError::new(Rule::SyntaxDecls, why).in_decl(&d.name)
    };
    if !declared(&p.snaps, &d.name).is_some_and(|first| std::ptr::eq(first, d)) {
        return Err(wrong("is declared twice"));
    }
    let own = types.snap_template(st, &d.name);
    let own = own.ok_or_else(|| wrong("has a field without one"))?;
    let same = (&own.params, own.is_struct, &own.variants) == (&d.params, d.is_struct, &d.variants);
    if !same {
        return Err(wrong("is not the one its declaration has"));
    }
    let made = d.inductive(st, p.types(), None).map_err(|e| wrong(&e))?;
    let own = p.inductives.with_key(made.inductive.key());
    let mut own = own.filter(|i| i.name == made.inductive.name);
    let is = |i: &Inductive| {
        (i.level_params, i.params, &i.r#type, &i.ctors, &i.group)
            == (
                made.inductive.level_params,
                made.inductive.params,
                &made.inductive.r#type,
                &made.inductive.ctors,
                &made.inductive.group,
            )
    };
    if !own.next().is_some_and(is) || own.next().is_some() {
        return Err(wrong("has another inductive type"));
    }
    if d.recursive != mentions_group(&made.inductive) {
        return Err(wrong("is wrong on whether it mentions itself"));
    }
    let rec = format!("{}.rec", d.type_name());
    let cases = d.cases_defs(st, &made, |st, u| k.recursor_type(st, &rec, u));
    let mut defs = cases.map_err(|e| wrong(&e))?;
    defs.extend(d.get_defs(st, &made));
    for own in &defs {
        let at = p.definitions.position(&own.name);
        if at.map(|at| &p.definitions[at]) != Some(own) {
            return Err(wrong("has another definition"));
        }
    }
    Ok(())
}

/// The `n` variables `k` binders out, the outermost first.
pub fn bounds(st: &mut Store, n: u32, k: u32) -> Vec<Tm> {
    (0..n).rev().map(|i| mk::bound(st, i + k)).collect()
}

/// `body` under a binder made by `mk` for each of `ts`, each under those
/// before it.
pub fn close(st: &mut Store, mk: fn(&mut Store, Tm, Tm) -> Tm, ts: &[Tm], body: Tm) -> Tm {
    ts.iter().rev().fold(body, |b, &t| mk(st, t, b))
}

/// The domains of a function type, each under those before it, and what it
/// ends in.
pub fn domains(st: &Store, mut t: Tm) -> (Vec<Tm>, Tm) {
    let mut out = vec![];
    while let View::Pi { domain, body } = st.tm_view(t) {
        out.push(domain);
        t = body;
    }
    (out, t)
}

fn shared(st: &Store, t: Tm) -> SharedTerm {
    SharedTerm::alone(st, t.0).expect("lowering leaves kernel terms only")
}

pub fn definition(
    st: &Store,
    level_params: u32,
    name: String,
    r#type: Tm,
    value: Tm,
) -> Definition {
    Definition {
        level_params,
        name,
        r#type: shared(st, r#type),
        value: shared(st, value),
        opaque_body: false,
    }
}
