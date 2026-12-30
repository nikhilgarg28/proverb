//! Const parameters of other types than `usize` (`types.param.const`) and
//! their arguments: the values in the types of a program, as Core has them
//! (`core.syntax.const.arg`). A value parameter `B` has one logical
//! variable, `B`, its value's snapshot.

use super::logic::{const_vars, len_tm, shape_type};
use super::{R, Types, unsupported};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::{tree, values};
use proverb_store::terms::Store;
use proverb_typed as t;
use std::collections::BTreeMap;
use std::sync::Arc;

/// The logical variables of the const parameter `a`: a `usize`'s two
/// ([`const_vars`]), or the value's.
pub(super) fn vars(a: &str, value: bool) -> Vec<String> {
    match value {
        true => vec![a.to_string()],
        false => const_vars(a).to_vec(),
    }
}

/// The snapshot of the argument `arg` for a parameter of the type `ty`.
pub(super) fn value_term(ty: &c::Ty, arg: &c::ValueArg) -> c::TmTree {
    let mut st = Store::new();
    let term = values::value_term(&mut st, ty, arg);
    tree::tree(&st, term)
}

/// The value `d` of the type `ty`, as Core has it.
fn datum(node: t::NodeId, ty: &c::Ty, d: &t::Data) -> R<c::Datum> {
    let all = |ds: &[t::Data], at: &dyn Fn(usize) -> Option<c::Ty>| {
        ds.iter()
            .enumerate()
            .map(|(i, d)| match at(i) {
                Some(ty) => datum(node, &ty, d),
                None => unsupported(node, "a value of another type than its parameter"),
            })
            .collect::<R<Vec<_>>>()
    };
    let known = |c| Ok(c::Datum::Const { c });
    match (d, ty) {
        (
            t::Data::Int(digits),
            c::Ty::Int {
                width,
                signed,
                size,
            },
        ) => match digits.parse::<c::Integer>() {
            Ok(value) => known(c::Const::Int {
                value,
                width: *width,
                signed: *signed,
                size: *size,
            }),
            Err(_) => unsupported(node, "an integer value beyond 128 bits"),
        },
        (t::Data::Bool(value), c::Ty::Bool) => known(c::Const::Bool { value: *value }),
        (t::Data::Char(scalar), c::Ty::Char) => known(c::Const::Char { scalar: *scalar }),
        (t::Data::Str(text), c::Ty::Str) => Ok(c::Datum::str(text)),
        (t::Data::Tuple(ds), _) if ds.is_empty() => known(c::Const::Unit),
        (t::Data::Tuple(ds), c::Ty::Tuple { elems, .. }) => Ok(c::Datum::Fields {
            xs: all(ds, &|i| elems.get(i).cloned())?,
        }),
        (t::Data::Array(ds), c::Ty::Array { elem, .. }) => Ok(c::Datum::Array {
            xs: all(ds, &|_| Some((**elem).clone()))?,
        }),
        (t::Data::Repeated(d), c::Ty::Array { elem, .. }) => Ok(c::Datum::Repeated {
            x: Box::new(datum(node, elem, d)?),
        }),
        (t::Data::Handle(d), c::Ty::Static { target }) => Ok(c::Datum::Handle {
            x: Box::new(datum(node, target, d)?),
        }),
        (t::Data::Slice { len, data }, c::Ty::Static { target }) => {
            let c::Ty::Slice { elem } = &**target else {
                return unsupported(node, "a value of another type than its parameter");
            };
            let array = c::Ty::Array {
                elem: elem.clone(),
                len: c::Len::Lit { n: *len },
            };
            Ok(c::Datum::Slice {
                n: *len,
                x: Box::new(datum(node, &array, data)?),
            })
        }
        _ => unsupported(node, "a value of another type than its parameter"),
    }
}

/// The argument `key` for a parameter of the type `ty`.
pub(super) fn argument(node: t::NodeId, ty: &c::Ty, key: &t::ValueKey) -> R<c::ValueArg> {
    Ok(match key {
        t::ValueKey::Param(name) => c::ValueArg::Param {
            name: name.clone().into(),
        },
        t::ValueKey::Data(d) => c::ValueArg::Data {
            d: datum(node, ty, d)?,
        },
    })
}

impl Types<'_> {
    /// The value argument `key` of the type `ty`, as a type of Core.
    pub(super) fn value_ty(&self, node: t::NodeId, ty: t::TyId, key: &t::ValueKey) -> R<c::Ty> {
        let ty = self.ty(&mut Store::new(), node, ty)?;
        let arg = Arc::new(argument(node, &ty, key)?);
        Ok(c::Ty::Value {
            r#type: Box::new(ty),
            arg,
        })
    }

    /// What the const argument `a` is in the logic, a number or a value's
    /// snapshot; `None` for a type.
    pub(super) fn const_arg(&self, node: t::NodeId, a: t::TyId) -> R<Option<c::TmTree>> {
        Ok(match self.d.ty(a) {
            t::Ty::Const(n) => Some(len_tm(n)),
            t::Ty::Value { ty, arg } => match self.value_ty(node, *ty, arg)? {
                c::Ty::Value { r#type, arg } => Some(value_term(&r#type, &arg)),
                _ => None,
            },
            _ => None,
        })
    }

    /// The const parameters among `params`, each with the type that it has in
    /// the logic: `Nat` for a number, and else its values' snapshot type.
    pub(super) fn const_types(&self, params: &[t::TyParam]) -> BTreeMap<String, c::TmTree> {
        let consts = params.iter().filter(|q| q.r#const);
        let typed = consts.filter_map(|q| {
            let ty = match q.of {
                Some(of) => self.snapshot_type(self.d.node, of).ok()?,
                None => tree::c("Nat", &[]),
            };
            Some((q.name.clone(), ty))
        });
        typed.collect()
    }

    /// The snapshot type of the values of a const parameter of the type `ty`
    /// of Core, which names no parameter.
    pub(super) fn value_image(&self, ty: &c::Ty) -> R<c::TmTree> {
        self.core_shape(self.d.node, "", ty, &[], &[])
            .map(shape_type)
    }

    /// Whether `ty` is the type of a const parameter that is a number.
    pub(super) fn is_number(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Nat | t::Ty::Int(t::IntTy::Usize))
    }
}
