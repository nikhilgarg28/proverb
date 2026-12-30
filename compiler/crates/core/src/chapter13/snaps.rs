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
use crate::layered::LayeredVec;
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
    parts: Parts,
}

/// Domains and fields in the current store, also used to check the
/// equations of an existing declaration without building a second one.
struct Parts {
    /// The parameters' types, each under those before it.
    params: Vec<Tm>,
    /// The types of each variant's fields, each under the parameters and the
    /// fields before it, and the universe it is in: 0 for a proof.
    fields: Vec<Vec<(Tm, u32)>>,
}

struct Lowered {
    ty: Tm,
    ctors: Vec<Tm>,
    parts: Parts,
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

    /// Case analysis into `Sort u`: the recursor, and for a type that
    /// mentions itself, whose recursor also takes what is known of its
    /// parts, a definition by it.
    pub fn cases(&self, st: &mut Store, u: u32) -> Tm {
        match self.recursive {
            true => mk::c(st, &self.cases_name(u), &[]),
            false => mk::c(st, &format!("{}.snap.rec", self.name), &[u]),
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
        let Lowered { ty, ctors, parts } = self.lower(st, types)?;
        let ctors = self
            .variants
            .iter()
            .zip(ctors)
            .map(|((v, _), t)| Ctor {
                name: self.ctor(v),
                r#type: shared(st, t),
            })
            .collect();
        Ok(Declared {
            inductive: Inductive {
                name: self.type_name(),
                params: parts.params.len() as u32,
                r#type: shared(st, ty),
                ctors,
                after,
            },
            parts,
        })
    }

    fn lower(&self, st: &mut Store, types: TypeDecls<'_>) -> Result<Lowered, String> {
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
        for i in 0..self.variants.len() {
            let parts = self.fields(st, i);
            let ts = lower_field_types(st, &scope, memo, &parts)?;
            let mut ty = self.applied(st, ts.len() as u32);
            for &(t, _) in ts.iter().rev() {
                ty = mk::pi(st, t, ty);
            }
            let r#type = close(st, mk::pi, &params, ty);
            ctors.push(r#type);
            fields.push(ts);
        }
        let sort = mk::sort(st, 1);
        let r#type = close(st, mk::pi, &params, sort);
        Ok(Lowered {
            ty: r#type,
            ctors,
            parts: Parts { params, fields },
        })
    }

    /// The type at its parameters, which are `k` binders out.
    fn applied(&self, st: &mut Store, k: u32) -> Tm {
        let head = mk::c(st, &self.type_name(), &[]);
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
        recursor: impl FnMut(&mut Store, u32) -> Result<Tm, String>,
    ) -> Result<Vec<Definition>, String> {
        self.cases_for(st, &d.parts, recursor)
    }

    /// Build the definitions after admission, when the inductive type
    /// itself is already present. Lower the fields with the current
    /// recursion information and keep them in this store.
    pub fn definitions(
        &self,
        st: &mut Store,
        types: TypeDecls<'_>,
        recursor: impl FnMut(&mut Store, u32) -> Result<Tm, String>,
    ) -> Result<Vec<Definition>, String> {
        let parts = self.lower(st, types)?.parts;
        let mut defs = self.cases_for(st, &parts, recursor)?;
        self.getters(st, &parts, |st, name, ty, value| {
            defs.push(definition(st, name, ty, value));
        });
        Ok(defs)
    }

    fn cases_for(
        &self,
        st: &mut Store,
        d: &Parts,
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
    fn cases_def(&self, st: &mut Store, d: &Parts, u: u32, rec: Tm) -> Result<Definition, String> {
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
            let ctor = mk::c(st, &self.ctor(v), &[]);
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
        let head = mk::c(st, &format!("{}.snap.rec", self.name), &[u]);
        let mut all = bounds(st, n, depth);
        all.extend(args);
        all.push(value);
        let body = mk::apps(st, head, all);
        let body = close(st, mk::lam, &binders, body);
        let value = close(st, mk::lam, &d.params, body);
        Ok(definition(st, self.cases_name(u), r#type, value))
    }

    /// The definitions that read a struct's fields; none for an enum or
    /// union. The type of a field that names those before it is read at
    /// those fields of the value (`SnapDecl.getDefs`).
    pub fn get_defs(&self, st: &mut Store, d: &Declared) -> Vec<Definition> {
        let mut out = vec![];
        self.getters(st, &d.parts, |st, name, ty, value| {
            out.push(definition(st, name, ty, value));
        });
        out
    }

    fn getters(&self, st: &mut Store, d: &Parts, mut emit: impl FnMut(&mut Store, String, Tm, Tm)) {
        let ([ts], true) = (&d.fields[..], self.is_struct) else {
            return;
        };
        let n = d.params.len() as u32;
        let m = ts.len() as u32;
        let names: Vec<String> = (self.fields(st, 0).iter())
            .map(|(f, _)| get_name(&self.name, st.name(*f)))
            .collect();
        let domain = self.applied(st, 0);
        for (i, &(t, u)) in ts.iter().enumerate() {
            // the field's type at a value one binder in from the parameters
            let at = map_free(st, t, 0, &mut |st, j, depth| {
                let Some(before) = (i as u32).checked_sub(1 + j) else {
                    return mk::bound(st, j - i as u32 + 1 + depth);
                };
                let get = mk::c(st, &names[before as usize], &[]);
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
            let cases = self.cases(st, u);
            let body = mk::apps(st, cases, args);
            let body = mk::lam(st, domain, body);
            let value = close(st, mk::lam, &d.params, body);
            emit(st, names[i].clone(), r#type, value);
        }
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
        levels: vec![u],
    };
    let checked = env.with_store(st, |env| env.infer(rec))?;
    stored::intern(st, checked.type_()).map(super::terms::TmId)
}

/// Checks the snapshot types of `p` after the first `library`, the logic
/// admitted in `k`: each is what its declaration says it is, at the
/// parameters and with the snapshot types that `p` has for its fields, and
/// the kernel's declarations of it are made from it
/// (`core.check.snapshot.inductive`). The parameters need no more: at any
/// that hold every variable the fields mention, the type is well formed. A
/// declaration without a snapshot type is sound too, since a value of it is
/// then one that proofs say nothing about.
pub(super) fn checked(k: &Kernel<'_>, st: &mut Store, p: &Program, library: usize) -> Chk<()> {
    (library..p.snaps.len()).try_for_each(|i| row_ok(k, st, p, i))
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
    let made = d.lower(st, p.types()).map_err(|e| wrong(&e))?;
    let name = d.type_name();
    let mut own = p
        .inductives
        .with_key(super::lookup::name_key(&name))
        .filter(|i| i.name == name);
    let Some(i) = own.next() else {
        return Err(wrong("has another inductive type"));
    };
    if own.next().is_some()
        || i.params != made.parts.params.len() as u32
        || !same_term(st, &i.r#type, made.ty)
        || i.ctors.len() != made.ctors.len()
        || !i
            .ctors
            .iter()
            .zip(&d.variants)
            .zip(made.ctors)
            .all(|((c, (v, _)), ty)| c.name == d.ctor(v) && same_term(st, &c.r#type, ty))
    {
        return Err(wrong("has another inductive type"));
    }
    if d.recursive != mentions_itself(i) {
        return Err(wrong("is wrong on whether it mentions itself"));
    }
    let cases = d.cases_for(st, &made.parts, |st, u| {
        k.recursor_type(st, &format!("{name}.rec"), u)
    });
    for own in cases.map_err(|e| wrong(&e))? {
        let at = p.definitions.position(&own.name);
        if at.map(|at| &p.definitions[at]) != Some(&own) {
            return Err(wrong("has another definition"));
        }
    }
    let mut valid = true;
    d.getters(st, &made.parts, |st, name, ty, value| {
        valid = valid
            && p.definitions.position(&name).is_some_and(|at| {
                let def = &p.definitions[at];
                def.name == name
                    && !def.opaque_body
                    && same_term(st, &def.r#type, ty)
                    && same_term(st, &def.value, value)
            });
    });
    if !valid {
        return Err(wrong("has another definition"));
    }
    Ok(())
}

/// The `n` variables `k` binders out, the outermost first.
fn bounds(st: &mut Store, n: u32, k: u32) -> Vec<Tm> {
    (0..n).rev().map(|i| mk::bound(st, i + k)).collect()
}

/// `body` under a binder made by `mk` for each of `ts`, each under those
/// before it.
fn close(st: &mut Store, mk: fn(&mut Store, Tm, Tm) -> Tm, ts: &[Tm], body: Tm) -> Tm {
    ts.iter().rev().fold(body, |b, &t| mk(st, t, b))
}

/// The domains of a function type, each under those before it, and what it
/// ends in.
fn domains(st: &Store, mut t: Tm) -> (Vec<Tm>, Tm) {
    let mut out = vec![];
    while let View::Pi { domain, body } = st.tm_view(t) {
        out.push(domain);
        t = body;
    }
    (out, t)
}

/// As in SharedTerm equality, compare stored terms only in a common
/// store. For a tree, retain structural equality even if interning
/// could normalize its spelling or reject an invalid numeral.
fn same_term(st: &mut Store, actual: &SharedTerm, expected: Tm) -> bool {
    if actual.is_stored() {
        actual.intern(st) == Ok(expected.0)
    } else {
        stored::unfold(st, expected.0).as_ref() == Some(&**actual)
    }
}

fn shared(st: &Store, t: Tm) -> SharedTerm {
    SharedTerm::alone(st, t.0).expect("lowering leaves kernel terms only")
}

fn definition(st: &Store, name: String, r#type: Tm, value: Tm) -> Definition {
    Definition {
        name,
        r#type: shared(st, r#type),
        value: shared(st, value),
        opaque_body: false,
    }
}
