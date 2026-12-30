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
use crate::proof_kernel::{CheckedLogicEnv, Ctor, Inductive, Term, stored};
use crate::shared::SharedTerm;
use proverb_store::terms::{Id, Store, Sym};
use serde::{Deserialize, Serialize};

mod complete;
pub use complete::{complete, derive, template, with_snapshots};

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
    /// Whether a field's type mentions the type itself.
    pub recursive: bool,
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
            && c.strip_prefix(&self.name)
                .is_some_and(|c| matches!(c, ".snap.cases0" | ".snap.cases1"))
    }

    /// The names of the definitions that come with it ([`Self::cases_defs`],
    /// [`Self::get_defs`]).
    pub fn definition_names(&self, st: &Store) -> Vec<String> {
        let mut out = vec![];
        if self.recursive {
            out.extend((0..2).map(|u| self.cases_name(u)));
        }
        if self.is_struct {
            let fields = self.fields_at(st, 0).into_iter();
            out.extend(fields.map(|f| get_name(&self.name, st.name(f))));
        }
        out
    }

    fn cases_name(&self, u: u32) -> String {
        format!("{}.snap.cases{u}", self.name)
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
    /// mentions itself, whose recursor also takes what is known of its
    /// parts, a definition by it.
    pub fn cases(&self, st: &mut Store, u: u32, mut us: Vec<u32>) -> Tm {
        match self.recursive {
            true => mk::c(st, &self.cases_name(u), &us),
            false => {
                us.push(u);
                mk::c(st, &format!("{}.snap.rec", self.name), &us)
            }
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

    /// The definitions of case analysis on a type that mentions itself, into
    /// `Sort 0` and `Sort 1`, from the type of its recursor at each; none for
    /// another type (`SnapDecl.casesDef`).
    pub fn cases_defs(
        &self,
        st: &mut Store,
        d: &Declared,
        mut recursor: impl FnMut(&mut Store, u32) -> Result<Tm, String>,
    ) -> Result<Vec<Definition>, String> {
        if !self.recursive {
            return Ok(vec![]);
        }
        (0..2)
            .map(|u| {
                let rec = recursor(st, u)?;
                self.cases_def(st, d, u, rec)
            })
            .collect()
    }

    /// Case analysis into `Sort u`, from the type `rec` of the recursor at
    /// that universe. The recursor has a motive for the type and one for
    /// each type its fields nest it in, then a case for each constructor of
    /// those, which also takes what the motives give for the parts. Here the
    /// other motives are trivial and what is known of a part is not used.
    fn cases_def(
        &self,
        st: &mut Store,
        d: &Declared,
        u: u32,
        rec: Tm,
    ) -> Result<Definition, String> {
        let n = d.params.len() as u32;
        let arms = d.fields.len() as u32;
        // the parameters, the motive, the arms, the value
        let mut binders = vec![];
        let domain = self.applied(st, 0);
        let sort = mk::sort(st, u);
        binders.push(mk::pi(st, domain, sort));
        for (i, (ts, (v, _))) in d.fields.iter().zip(&self.variants).enumerate() {
            let (i, m) = (i as u32, ts.len() as u32);
            // under the parameters, the motive and the arms before this one
            let ctor = self.constant(st, &self.ctor(v));
            let mut args = bounds(st, n, i + 1 + m);
            args.extend(bounds(st, m, 0));
            let made = mk::apps(st, ctor, args);
            let motive = mk::bound(st, i + m);
            let mut ty = mk::app(st, motive, made);
            for (j, &(t, _)) in ts.iter().enumerate().rev() {
                let t = shift_at(st, t, i + 1, j as u32);
                ty = mk::pi(st, t, ty);
            }
            binders.push(ty);
        }
        let depth = arms + 2;
        binders.push(self.applied(st, arms + 1));

        let (trivial, star) = match u {
            0 => (mk::c(st, "True", &[]), mk::c(st, "True.intro", &[])),
            _ => (mk::c(st, "PUnit", &[1]), mk::c(st, "PUnit.unit", &[1])),
        };
        let mut ty = rec;
        for p in bounds(st, n, depth) {
            let View::Pi { body, .. } = st.tm_view(ty) else {
                return Err("the recursor has too few parameters".into());
            };
            ty = instantiate(st, body, p);
        }
        let major = self.applied(st, depth);
        let (mut args, mut motives) = (vec![], 0);
        while let View::Pi { domain, body } = st.tm_view(ty) {
            // past the cases comes the value
            if domain == major {
                break;
            }
            let (ds, end) = domains(st, domain);
            let arg = if matches!(st.tm_view(end), View::Sort { .. }) {
                motives += 1;
                match (&ds[..], motives) {
                    (_, 1) => mk::bound(st, arms + 1),
                    ([t], _) => mk::lam(st, *t, trivial),
                    _ => return Err("a motive that takes other than one value".into()),
                }
            } else {
                let i = args.len() - motives;
                let k = ds.len() as u32;
                let body = match d.fields.get(i) {
                    Some(ts) => {
                        let arm = mk::bound(st, arms - i as u32 + k);
                        let ys = bounds(st, ts.len() as u32, k - ts.len() as u32);
                        mk::apps(st, arm, ys)
                    }
                    None => star,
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
        let r#type = close(st, mk::pi, &d.params, to);
        let mut us = self.levels(st);
        us.push(u);
        let head = mk::c(st, &format!("{}.snap.rec", self.name), &us);
        let mut all = bounds(st, n, depth);
        all.extend(args);
        all.push(value);
        let body = mk::apps(st, head, all);
        let body = close(st, mk::lam, &binders, body);
        let value = close(st, mk::lam, &d.params, body);
        Ok(definition(
            st,
            d.inductive.level_params,
            self.cases_name(u),
            r#type,
            value,
        ))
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
            let cases = self.cases(st, u, us);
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

/// Whether a constructor's field mentions the type `i` itself.
pub fn mentions_itself(i: &Inductive) -> bool {
    let in_field = |st: &Store, t: Id| {
        let (fields, _) = domains(st, Tm(t));
        fields
            .iter()
            .any(|&f| super::terms::names_constant(st, f, &i.name))
    };
    (i.ctors.iter()).any(|c| c.r#type.read(in_field) == Some(true))
}

/// The type of the recursor `rec` at the universe `u`, as `env` has it.
pub fn recursor_type(
    st: &mut Store,
    env: &mut CheckedLogicEnv,
    rec: &str,
    u: u32,
) -> Result<Tm, String> {
    let rec = Term::Constant {
        name: rec.to_string(),
        levels: vec![u.into()],
    };
    let checked = env.with_store(st, |env| env.infer(rec))?;
    stored::intern(st, checked.type_()).map(super::terms::TmId)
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
        (i.params, &i.r#type, &i.ctors)
            == (
                made.inductive.params,
                &made.inductive.r#type,
                &made.inductive.ctors,
            )
    };
    if !own.next().is_some_and(is) || own.next().is_some() {
        return Err(wrong("has another inductive type"));
    }
    if d.recursive != mentions_itself(&made.inductive) {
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
