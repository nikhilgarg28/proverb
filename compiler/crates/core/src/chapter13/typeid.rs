//! Type keys (`logic.typeid`, `Kernel.typeIdOf`). The trait the library
//! binds to `Typed` has one member, the type's key, a `TypeId`: a tree of
//! `Atom n` leaves under `App` nodes. A type's key is its constructor's
//! atom applied to its parts' keys in order, a path the atom `0` applied to
//! its bytes, so different types have different keys
//! (`Proverb.Machine.TypeId.encode_inj`). A type with a logical index, a
//! dependent tuple, a function pointer or a trait value has none.

use super::tree::{app, apps, bound, c, lam, nat, var};
use super::{Len, TmTree as Tm, Ty};

/// The trait bound to the prelude's `Typed` (`core.check.bound`).
pub const TYPED: &str = "Typed";

pub fn atom(n: u64) -> Tm {
    app(c("TypeId.Atom", &[]), nat(n as u128))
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
        Ty::Array {
            elem,
            len: Len::Lit { n },
        } => spine(9, vec![type_id_of(dict, elem)?, atom(*n)]),
        Ty::Slice { elem } => spine(10, vec![type_id_of(dict, elem)?]),
        Ty::Tuple { elems, proofs } if proofs.is_empty() => spine(11, all(elems)?),
        _ => return None,
    })
}

/// Whether `t` has a key, its type parameters by `param`.
pub fn typed_by(param: &dyn Fn(&str) -> bool, t: &Ty) -> bool {
    match t {
        Ty::Param { name } => param(name),
        Ty::Named { args, indices, .. } => {
            indices.is_empty() && args.iter().all(|u| typed_by(param, u))
        }
        Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Float { .. } | Ty::Str | Ty::Never => true,
        Ty::Ptr { target } => typed_by(param, target),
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
pub fn params_of(t: &Ty) -> Vec<String> {
    fn go(t: &Ty, out: &mut Vec<String>) {
        match t {
            Ty::Param { name } => {
                if !out.contains(name) {
                    out.push(name.clone())
                }
            }
            Ty::Named { args, .. } => args.iter().for_each(|u| go(u, out)),
            Ty::Tuple { elems, .. } => elems.iter().for_each(|u| go(u, out)),
            Ty::Ptr { target: u } | Ty::Array { elem: u, .. } | Ty::Slice { elem: u } => go(u, out),
            _ => {}
        }
    }
    let mut out = vec![];
    go(t, &mut out);
    out
}

/// What a layout key is built with ([`layout_key`]): terms in a store for
/// the kernel, trees for elaboration.
pub trait KeyBuilder {
    type Key: Clone;
    /// `TypeId.Atom n`.
    fn atom(&mut self, n: u64) -> Self::Key;
    /// `TypeId.App f x`.
    fn app(&mut self, f: Self::Key, x: Self::Key) -> Self::Key;
    /// `TypeId.Atom` at an array's length.
    fn len(&mut self, n: &Len) -> Self::Key;
    /// The key of a type parameter, or of an associated type of one; none
    /// where it is not known.
    fn open(&mut self, t: &Ty) -> Option<Self::Key>;

    fn spine(&mut self, head: LayoutHead, parts: Vec<Self::Key>) -> Self::Key {
        let first = self.atom(head as u64);
        parts.into_iter().fold(first, |f, x| self.app(f, x))
    }

    /// A path's key: its bytes.
    fn path(&mut self, name: &str) -> Self::Key {
        let bytes = name.bytes().map(|b| self.atom(b.into())).collect();
        self.spine(LayoutHead::Path, bytes)
    }
}

/// The constructor a layout key names (`Kernel.layoutKey`).
#[derive(Clone, Copy)]
pub enum LayoutHead {
    Path = 0,
    Named = 1,
    Int = 2,
    Bool = 3,
    Char = 4,
    Float = 5,
    Str = 6,
    Never = 7,
    Ptr = 8,
    Array = 9,
    Slice = 10,
    Tuple = 11,
    Fn = 12,
    /// Every logical type: none takes any bytes.
    Logical = 13,
    Any = 14,
    AnyParam = 15,
    AnyBinder = 16,
    AnyBound = 17,
}

/// The layout key of a normalized runtime type (`Kernel.layoutKey`,
/// `mach.value`): what `Layout.of` is at. Types of different run-time
/// layout have different keys, whatever their snapshot types: a union and
/// an enum of the same variants, or `Snap<u32>` and `u32`. Unlike a type's
/// key ([`type_id_of`]) it is total, and it leaves out what no layout
/// depends on: a logical index, which logical type a logical part has, a
/// function pointer's signature, and that an integer is `usize` or `isize`
/// where the target's width is known.
pub fn layout_key<K: KeyBuilder>(k: &mut K, t: &Ty) -> Option<K::Key> {
    use LayoutHead as H;
    fn all<K: KeyBuilder>(k: &mut K, ts: &[Ty]) -> Option<Vec<K::Key>> {
        ts.iter().map(|t| layout_key(k, t)).collect()
    }
    let (head, parts) = match t {
        // a binder of a trait value type around it, by its position
        Ty::Param { name } if super::any_binder_depth(name).is_some() => {
            (H::AnyParam, vec![k.path(name)])
        }
        Ty::Param { .. } | Ty::Assoc { .. } => return k.open(t),
        Ty::Named { name, args, .. } => {
            let mut parts = vec![k.path(name)];
            parts.extend(all(k, args)?);
            (H::Named, parts)
        }
        Ty::Int {
            width,
            signed,
            size,
        } => {
            let unknown = *size && *width == 0;
            (H::Int, int_parts(k, *width, *signed, unknown))
        }
        Ty::Bool => (H::Bool, vec![]),
        Ty::Char => (H::Char, vec![]),
        Ty::Float { width } => (H::Float, vec![k.atom((*width).into())]),
        Ty::Str => (H::Str, vec![]),
        Ty::Never => (H::Never, vec![]),
        Ty::Ptr { target } => (H::Ptr, vec![layout_key(k, target)?]),
        Ty::Array { elem, len } => (H::Array, vec![layout_key(k, elem)?, k.len(len)]),
        Ty::Slice { elem } => (H::Slice, vec![layout_key(k, elem)?]),
        Ty::Tuple { elems, .. } => (H::Tuple, all(k, elems)?),
        Ty::FnPtr { .. } | Ty::ExternFn { .. } => (H::Fn, vec![]),
        Ty::Logical { .. } => (H::Logical, vec![]),
        Ty::Any { binders, body, .. } => {
            let mut parts = vec![layout_key(k, body)?];
            for (bounds, _) in binders {
                let mut keys = vec![];
                for (r#trait, args) in bounds {
                    let mut parts = vec![k.path(r#trait)];
                    parts.extend(all(k, args)?);
                    keys.push(k.spine(H::AnyBound, parts));
                }
                parts.push(k.spine(H::AnyBinder, keys));
            }
            (H::Any, parts)
        }
    };
    Some(k.spine(head, parts))
}

/// An integer type's parts in a layout key: `unknown` where it is as wide
/// as the target's addresses and that width is not known.
pub fn int_parts<K: KeyBuilder>(
    k: &mut K,
    width: u32,
    signed: bool,
    unknown: bool,
) -> Vec<K::Key> {
    vec![
        k.atom(width.into()),
        k.atom(signed.into()),
        k.atom(unknown.into()),
    ]
}

/// Layout keys as trees, the key of an open type given by `open`.
pub struct TreeKeys<F>(pub F);

impl<F: FnMut(&Ty) -> Option<Tm>> KeyBuilder for TreeKeys<F> {
    type Key = Tm;
    fn atom(&mut self, n: u64) -> Tm {
        atom(n)
    }
    fn app(&mut self, f: Tm, x: Tm) -> Tm {
        apps(c("TypeId.App", &[]), [f, x])
    }
    fn len(&mut self, n: &Len) -> Tm {
        let n = match n {
            Len::Lit { n } => nat(u128::from(*n)),
            Len::Param { name } => var(name),
        };
        app(c("TypeId.Atom", &[]), n)
    }
    fn open(&mut self, t: &Ty) -> Option<Tm> {
        (self.0)(t)
    }
}
