//! Type keys (`logic.typeid`, `Kernel.typeIdOf`). The trait the library
//! binds to `Typed` has one member, the type's key, a `TypeId`: a tree of
//! `Atom n` leaves under `App` nodes. A type's key is its constructor's
//! atom applied to its parts' keys in order, a path the atom `0` applied to
//! its bytes, a const argument the atom of its number under an atom of its
//! own, a value the key of its data after its type's, so different types have different keys
//! (`Proverb.Machine.TypeId.encode_inj`). A type with a logical index, a
//! dependent tuple, a function pointer or a trait value has none.

use super::tree::{app, apps, bound, c, lam, nat, var};
use super::{Const, Datum, Len, List, Name, TmTree as Tm, Ty, ValueArg};

/// The trait bound to the prelude's `Typed` (`core.check.bound`).
pub const TYPED: &str = "Typed";

/// The evidence name that a type is `Typed` by its structure
/// (`Kernel.typedImplName`, `core.check.evidence`).
pub const STRUCTURE: &str = "typed.structure";

/// The evidence that `t` is `Typed` by its structure.
pub fn structure(t: &Ty) -> super::Ev {
    super::Ev::Impl {
        name: STRUCTURE.into(),
        types: [t.clone()].into_iter().collect(),
        indices: List::new(),
        reqs: List::new(),
    }
}

pub fn atom(n: u64) -> Tm {
    number(n as u128)
}

fn number(n: u128) -> Tm {
    app(c("TypeId.Atom", &[]), nat(n))
}

pub fn spine(head: u64, parts: Vec<Tm>) -> Tm {
    parts
        .into_iter()
        .fold(atom(head), |f, x| apps(c("TypeId.App", &[]), [f, x]))
}

/// A path's key: its bytes under the atom `0`.
pub fn path(name: &str) -> Tm {
    spine(0, name.bytes().map(|b| atom(b as u64)).collect())
}

/// The key in a dictionary `w` of `Typed` for the type variable `a`: its
/// one field.
pub fn typed_key(model: &str, w: Tm) -> Tm {
    let me = var(model);
    apps(
        c("Typed.interface.rec", &[1]),
        [
            me.clone(),
            lam(app(c("Typed.interface", &[]), me), c("TypeId", &[])),
            lam(c("TypeId", &[]), bound(0)),
            w,
        ],
    )
}

/// `t`'s key, a type parameter's read from its dictionary `dict`.
pub fn type_id_of(dict: &dyn Fn(&str) -> Tm, t: &Ty) -> Option<Tm> {
    let all = |ts: &[Ty]| {
        ts.iter()
            .map(|u| type_id_of(dict, u))
            .collect::<Option<Vec<_>>>()
    };
    let flag = |b: bool| atom(b as u64);
    Some(match t {
        Ty::Param { name } => dict(name),
        Ty::Named {
            name,
            args,
            indices,
            ..
        } if indices.is_empty() => {
            let mut parts = vec![path(name)];
            parts.extend(all(args)?);
            spine(1, parts)
        }
        Ty::Int {
            width,
            signed,
            size,
        } => spine(2, vec![atom(*width as u64), flag(*signed), flag(*size)]),
        Ty::Bool => atom(3),
        Ty::Char => atom(4),
        Ty::Float { width } => spine(5, vec![atom(*width as u64)]),
        Ty::Str => atom(6),
        Ty::Never => atom(7),
        Ty::Ptr { target } => spine(8, vec![type_id_of(dict, target)?]),
        Ty::Static { target } => spine(13, vec![type_id_of(dict, target)?]),
        Ty::Array {
            elem,
            len: Len::Lit { n },
        } => spine(9, vec![type_id_of(dict, elem)?, atom(*n)]),
        Ty::Slice { elem } => spine(10, vec![type_id_of(dict, elem)?]),
        Ty::Tuple { elems, proofs } if proofs.is_empty() => spine(11, all(elems)?),
        Ty::Const {
            arg: Len::Lit { n },
        } => spine(12, vec![atom(*n)]),
        Ty::Value { r#type, arg } => match &**arg {
            ValueArg::Data { d } => spine(14, vec![type_id_of(dict, r#type)?, data_key(d)?]),
            ValueArg::Param { .. } | ValueArg::Named { .. } => return None,
        },
        _ => return None,
    })
}

/// A constant's key, its kind first (`TypeKey.constKey`).
fn const_key(c: &Const) -> Tm {
    let flag = |b: bool| atom(b as u64);
    match c {
        Const::Int {
            value,
            width,
            signed,
            size,
        } => {
            let part = |of: bool| match value.is_negative() == of {
                true => value.magnitude(),
                false => 0,
            };
            let parts = [part(false), part(true)].map(number);
            let mut parts = parts.to_vec();
            parts.extend([atom(*width as u64), flag(*signed), flag(*size)]);
            spine(0, parts)
        }
        Const::Bool { value } => spine(1, vec![flag(*value)]),
        Const::Char { scalar } => spine(2, vec![atom(*scalar as u64)]),
        Const::Unit => spine(3, vec![]),
        Const::Str { value } => spine(4, vec![path(value)]),
    }
}

/// The key of a value in a type (`core.check.const.arg`), its shape first
/// (`TypeKey.dataKey`). An argument names no static and no module, so
/// neither has one.
fn data_key(d: &Datum) -> Option<Tm> {
    let all = |xs: &[Datum]| xs.iter().map(data_key).collect::<Option<Vec<_>>>();
    Some(match d {
        Datum::Const { c } => spine(0, vec![const_key(c)]),
        Datum::Fields { xs } => spine(1, all(xs)?),
        Datum::Variant { v, xs } => {
            let mut parts = vec![path(v)];
            parts.extend(all(xs)?);
            spine(2, parts)
        }
        Datum::Array { xs } => spine(3, all(xs)?),
        Datum::Repeated { x } => spine(4, vec![data_key(x)?]),
        Datum::Handle { x } => spine(5, vec![data_key(x)?]),
        Datum::Slice { n, x } => spine(6, vec![atom(*n), data_key(x)?]),
        Datum::Address { .. } | Datum::Within { .. } => return None,
    })
}

/// Whether `t` has a key, its type parameters by `param`.
pub fn typed_by(param: &dyn Fn(&str) -> bool, t: &Ty) -> bool {
    match t {
        Ty::Param { name } => param(name),
        Ty::Named { args, indices, .. } => {
            indices.is_empty() && args.iter().all(|u| typed_by(param, u))
        }
        Ty::Int { .. }
        | Ty::Bool
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Str
        | Ty::Never
        | Ty::Const {
            arg: Len::Lit { .. },
        } => true,
        Ty::Value { arg, .. } => arg.param().is_none(),
        Ty::Ptr { target } | Ty::Static { target } => typed_by(param, target),
        Ty::Array {
            elem,
            len: Len::Lit { .. },
        }
        | Ty::Slice { elem } => typed_by(param, elem),
        Ty::Tuple { elems, proofs } => {
            proofs.is_empty() && elems.iter().all(|u| typed_by(param, u))
        }
        _ => false,
    }
}

/// The type parameters `t` names, each once, in order.
pub fn params_of(t: &Ty) -> Vec<Name> {
    fn go(t: &Ty, out: &mut Vec<Name>) {
        match t {
            Ty::Param { name } => {
                if !out.contains(name) {
                    out.push(*name)
                }
            }
            Ty::Named { args, .. } => args.iter().for_each(|u| go(u, out)),
            Ty::Tuple { elems, .. } => elems.iter().for_each(|u| go(u, out)),
            Ty::Ptr { target: u }
            | Ty::Static { target: u }
            | Ty::Array { elem: u, .. }
            | Ty::Slice { elem: u } => go(u, out),
            _ => {}
        }
    }
    let mut out = vec![];
    go(t, &mut out);
    out
}
