//! Arguments for const parameters of other types than `usize`
//! (`core.syntax.const.arg`, `core.check.const.arg`): the values that a
//! program's types have as arguments, their terms, and which are well formed.

use super::any::{datum_key, ty_key};
use super::kernel::{Kernel, const_var_terms, int_const, lead_at, lower_closed_at};
use super::lookup::declared;
use super::naming::Table;
use super::terms::mk;
use super::{Const, Datum, Definition, Program, Tm, Ty, TyParam, ValueArg};
use crate::intern::FxSet;
use proverb_store::terms::Store;

/// The logic's constant for the value `d` of the type `t`, one for equal
/// values (`Kernel.valueName`).
pub fn value_name(st: &Store, t: &Ty, d: &Datum) -> String {
    format!("Value#(value {} {})", ty_key(st, t), datum_key(d))
}

/// The snapshot of an argument for a const parameter of the type `t`: a
/// parameter's is a variable, a scalar is written out, and any other value
/// is its constant (`Kernel.valueTerm`).
pub fn value_term(st: &mut Store, t: &Ty, a: &ValueArg) -> Tm {
    let d = match a {
        ValueArg::Param { name } => return mk::var(st, name),
        ValueArg::Data { d } => d,
    };
    if let Datum::Const { c } = d {
        match c {
            Const::Int {
                value,
                width,
                signed,
                ..
            } => return int_const(st, *value, *width, *signed),
            Const::Bool { value } => {
                return mk::c(st, if *value { "Bool.true" } else { "Bool.false" }, &[]);
            }
            Const::Char { scalar } => {
                return super::tree::id(st, &super::tree::char_const(u128::from(*scalar)));
            }
            Const::Unit | Const::Str { .. } => {}
        }
    }
    let name = value_name(st, t, d);
    mk::c(st, &name, &[])
}

/// What the argument `t` puts for the variables of the const parameter `a`
/// at the pointer width `width`, or none where `t` is a type
/// (`Kernel.argTerms`).
pub(super) fn arg_terms(st: &mut Store, width: u32, a: &str, t: &Ty) -> Option<Vec<(String, Tm)>> {
    match t {
        Ty::Const { arg } => Some(const_var_terms(st, width, a, arg).into()),
        Ty::Value { r#type, arg } => Some(vec![(a.to_string(), value_term(st, r#type, arg))]),
        _ => None,
    }
}

/// The values other than scalars that a type has as arguments, those in
/// their types before them (`Kernel.valuesIn`).
pub fn values_in<'t>(t: &'t Ty, out: &mut Vec<(&'t Ty, &'t Datum)>) {
    let all = |ts: &'t [Ty], out: &mut Vec<_>| ts.iter().for_each(|t| values_in(t, out));
    match t {
        Ty::Value { r#type, arg } => {
            values_in(r#type, out);
            match &**arg {
                ValueArg::Param { .. } => {}
                ValueArg::Data {
                    d: Datum::Const { .. },
                } => {}
                ValueArg::Data { d } => out.push((r#type, d)),
            }
        }
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. } => values_in(t, out),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            all(ts, out)
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            values_in(ret, out);
            all(params, out)
        }
        Ty::Any { binders, body, .. } => {
            let bounds = binders.iter().flat_map(|b| &b.0);
            bounds
                .flat_map(|b| b.types())
                .for_each(|t| values_in(t, out));
            values_in(body, out)
        }
        _ => {}
    }
}

/// What the types and the bounds of parameters name
/// (`Kernel.paramNames`).
fn param_names<'t>(params: &'t [TyParam], out: &mut Vec<&'t str>) {
    for q in params {
        q.ty.iter().for_each(|t| names_in(t, out));
        for b in &q.bounds {
            out.push(&b.r#trait);
            b.types().for_each(|t| names_in(t, out));
        }
    }
}

/// What a type names: the declarations, with those of the types of its
/// arguments for const parameters (`Kernel.namesIn`).
pub(super) fn names_in<'t>(t: &'t Ty, out: &mut Vec<&'t str>) {
    let all = |ts: &'t [Ty], out: &mut Vec<_>| ts.iter().for_each(|t| names_in(t, out));
    match t {
        Ty::Named { name, args, .. }
        | Ty::Assoc {
            r#trait: name,
            args,
            ..
        } => {
            out.push(name);
            all(args, out)
        }
        Ty::Value { r#type: t, .. }
        | Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. } => names_in(t, out),
        Ty::Tuple { elems, .. } => all(elems, out),
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            names_in(ret, out);
            all(params, out)
        }
        Ty::Any { binders, body, .. } => {
            for b in binders.iter().flat_map(|b| &b.0) {
                out.push(&b.0);
                b.types().for_each(|t| names_in(t, out));
            }
            names_in(body, out)
        }
        _ => {}
    }
}

/// Whether the type `t` leads to the declaration `n` in any number of steps:
/// through what fields, parameters and associated types name
/// (`Kernel.Program.reaches`, `core.syntax.const.arg`).
pub(super) fn leads_to(p: &Program, t: &Ty, n: &str) -> bool {
    // the implementations of a trait are asked for once each
    let mut seen: FxSet<String> = FxSet::default();
    let mut next: Vec<String> = vec![];
    let push = |from: Vec<&str>, next: &mut Vec<String>| {
        next.extend(from.into_iter().map(str::to_string));
    };
    let mut names = vec![];
    names_in(t, &mut names);
    push(names, &mut next);
    while let Some(x) = next.pop() {
        if x == n {
            return true;
        }
        if !seen.insert(x.clone()) {
            continue;
        }
        let mut names = vec![];
        if let Some(d) = declared(&p.structs, &x) {
            param_names(&d.type_params, &mut names);
            d.fields.iter().for_each(|f| names_in(&f.1, &mut names));
        }
        if let Some(d) = declared(&p.enums, &x) {
            param_names(&d.type_params, &mut names);
            let payloads = d.variants.iter().flat_map(|v| &v.1);
            payloads.for_each(|t| names_in(t, &mut names));
        }
        if let Some(t) = declared(&p.traits, &x) {
            for q in &lead_at(t, vec![]) {
                let mut of_lead = vec![];
                param_names(std::slice::from_ref(q), &mut of_lead);
                push(of_lead, &mut next);
            }
            names.extend(t.assoc_bounds.iter().map(|b| &*b.1.r#trait));
            for i in p.impls.iter().filter(|i| i.r#trait == x) {
                param_names(&i.type_params, &mut names);
                i.assoc_tys.iter().for_each(|t| names_in(&t.1, &mut names));
            }
        }
        push(names, &mut next);
    }
    false
}

/// The value is written in the one form that equal values share
/// (`core.check.const.arg`, `Kernel.canonical`): an array of equal elements is a
/// repeated value, and one of none is written out.
pub(super) fn canonical(d: &Datum) -> bool {
    match d {
        Datum::Const { .. } => true,
        Datum::Fields { xs } | Datum::Variant { xs, .. } => xs.iter().all(canonical),
        Datum::Array { xs } => {
            xs.iter().all(canonical) && (xs.is_empty() || xs.iter().any(|x| *x != xs[0]))
        }
        Datum::Repeated { x } | Datum::Handle { x } => canonical(x),
        Datum::Slice { n, x } => {
            canonical(x)
                && match &**x {
                    Datum::Array { xs } => xs.len() as u64 == *n,
                    Datum::Repeated { .. } => *n != 0,
                    _ => false,
                }
        }
        Datum::Address { .. } | Datum::Within { .. } => false,
    }
}

impl Kernel<'_> {
    /// `t` may be the type of a const parameter (`core.syntax.const.arg`,
    /// `Kernel.Program.valueTypeOk`): it names no parameter, is plain, and
    /// has no proof, logical field, `Ptr` or function pointer, nor has what a
    /// handle in it leads to, which may be a text or a slice too.
    pub(super) fn value_type_ok(&self, st: &mut Store, t: &Ty) -> bool {
        self.value_type(st, &mut FxSet::default(), t)
    }

    /// `seen` holds the types on the way, by their keys.
    fn value_type(&self, st: &mut Store, seen: &mut FxSet<String>, t: &Ty) -> bool {
        let t = self.norm_ty(st, t);
        if !seen.insert(ty_key(st, &t)) {
            return true;
        }
        let mut all = |st: &mut Store, ts: &[Ty]| ts.iter().all(|t| self.value_type(st, seen, t));
        match &t {
            Ty::Int { .. } | Ty::Bool | Ty::Char => true,
            Ty::Static { target } => match &**target {
                Ty::Str => true,
                Ty::Slice { elem } => self.value_type(st, seen, elem),
                u => self.value_type(st, seen, u),
            },
            Ty::Array {
                elem,
                len: super::Len::Lit { .. },
            } => self.value_type(st, seen, elem),
            Ty::Tuple { elems, proofs } if proofs.is_empty() => all(st, elems),
            Ty::Named { args, indices, .. } if indices.is_empty() => {
                let closed = |t: &Ty| {
                    let mut ps = vec![];
                    super::kernel::ty_params_of(t, &mut ps);
                    super::kernel::const_params_of(t, &mut ps);
                    ps.is_empty()
                };
                if !self.plain(st, &t) || !args.iter().all(closed) {
                    return false;
                }
                if let Some(fs) = self.fields_of(st, &t) {
                    return fs.iter().all(|f| self.value_type(st, seen, &f.1));
                }
                let vs = self.variants(st, &t);
                vs.is_some_and(|vs| vs.iter().all(|v| all(st, &v.1)))
            }
            _ => false,
        }
    }
}

/// The definitions of the values, other than scalars, that the types of `p`
/// have as arguments, each once (`Kernel.Program.valuesWritten`). A value
/// that is none of its type has no definition, and the checker says why.
pub(super) fn definitions(st: &mut Store, p: &Program, values: &[(Ty, Datum)]) -> Vec<Definition> {
    if values.is_empty() {
        return vec![];
    }
    let k = Kernel::of_types(p);
    let mut named = FxSet::default();
    let mut out = vec![];
    for (t, d) in values {
        let name = value_name(st, t, d);
        if !named.insert(name.clone()) {
            continue;
        }
        let r#type = k.image(st, t);
        let Ok(value) = k.argument(st, t, d) else {
            continue;
        };
        let lowered = [r#type, value].map(|t| lower_closed_at(st, p.types(), t));
        if let [Ok(r#type), Ok(value)] = lowered {
            out.push(Definition {
                level_params: 0,
                name,
                r#type,
                value,
                opaque_body: false,
            });
        }
    }
    out
}

/// The types that a row writes only in its bounds, and an implementation in
/// its trait's arguments and its associated types: where a value may stand
/// beside those of [`super::any::row_tys`].
pub(super) fn beside<'t>(p: &'t Program, table: Table, i: usize, f: &mut dyn FnMut(&'t Ty)) {
    let bounds = |qs: &'t [TyParam], f: &mut dyn FnMut(&'t Ty)| {
        let bounds = qs.iter().flat_map(|q| &q.bounds);
        bounds.flat_map(|b| b.types()).for_each(f);
    };
    match table {
        Table::Struct => bounds(&p.structs[i].type_params, f),
        Table::Enum => bounds(&p.enums[i].type_params, f),
        Table::Trait => {
            let t = &p.traits[i];
            bounds(&t.param_decls, f);
            let own = t.assoc_bounds.iter().map(|b| &b.1).chain(&t.supers);
            own.flat_map(|b| b.types()).for_each(&mut *f);
            (t.members.iter()).for_each(|m| bounds(&m.1.type_params, f));
        }
        Table::Impl => {
            let i = &p.impls[i];
            bounds(&i.type_params, f);
            i.args
                .iter()
                .chain(i.assoc_tys.iter().map(|a| &a.1))
                .for_each(f);
        }
        _ => {}
    }
}

/// Every value, other than a scalar, that the types of `p` have as an
/// argument, in the declarations after those of `library`.
pub(super) fn written(p: &Program, library: &Program) -> Vec<(Ty, Datum)> {
    let mut out = vec![];
    let mut add = |t: &Ty| {
        let mut here = vec![];
        values_in(t, &mut here);
        out.extend(here.into_iter().map(|(t, d)| (t.clone(), d.clone())));
    };
    for (table, i) in super::consts::rows_after(p, Some(library)) {
        let mut types = vec![];
        beside(p, table, i, &mut |t| types.push(t));
        super::any::row_types(p, table, i, &mut types);
        types.into_iter().for_each(&mut add);
    }
    for (_, sig) in super::consts::signatures_after(p, Some(library)) {
        sig.types().for_each(&mut add);
    }
    let erased = p.erased_fns.iter().skip(library.erased_fns.len());
    let erased = erased.filter_map(|(_, (_, body))| body.as_ref());
    erased.for_each(|body| body.written_types(&mut |t| add(t)));
    for i in library.bodies.len()..p.bodies.len() {
        p.bodies.read(i).written_types(&mut |t| add(t));
    }
    out
}
