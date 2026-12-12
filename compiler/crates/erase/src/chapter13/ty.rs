//! Runtime types of chapter 13 Core.
//!
//! A [`RTy`] is a closed, normalized core type with everything erasure
//! ignores taken out: logical indices are dropped, an associated type is
//! replaced by the type its implementation gives, and a logical type is
//! [`RTy::Erased`]. Two core types with one `RTy` have one runtime
//! representation, so `RTy` is the key under which types, struct and enum
//! instances and function instances are interned.

use proverb_core::chapter13::{self as c, Len, Ty, TyParam};
use std::fmt;

use super::{Cx, unsupported};
use crate::Result;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum RTy {
    Int {
        bits: u32,
        signed: bool,
    },
    Bool,
    Char,
    Float(u32),
    Ptr(Box<RTy>),
    Array(Box<RTy>, u64),
    Slice(Box<RTy>),
    Str,
    Tuple(Vec<RTy>),
    /// A struct or enum declared in the program, at its type arguments.
    Named {
        name: String,
        args: Vec<RTy>,
    },
    FnPtr(Vec<(crate::Mode, RTy)>, Box<RTy>),
    /// `!`: no value exists, so any representation serves; it is `()`.
    Never,
    /// A logical type: nothing at run time.
    Erased,
    /// The member table of a trait: a function pointer per runtime member,
    /// of the shared ABI (`body::thunk_abi`).
    Table(String),
    /// A type record, a type argument's witness in the shared ABI: its size,
    /// its alignment, its drop `fn(*u8 record, *u8 value)` and the records
    /// of `n` type arguments (issues/witness-table-dictionaries.md, R1).
    Record(usize),
    /// Type binder `i` of the trait value type `d` levels out, inside a
    /// trait value type's bounds and body (`c::any_binder(d, i)`). The body
    /// holds no binder inline (`gen.any.layout`), so its layout does not
    /// depend on what the binder stands for: it is laid out as a byte.
    Hidden(usize, usize),
    /// A trait value type (`core.any.dyn`, `gen.any.compile`): its type
    /// binders' bounds, the runtime types of its cell, and its body. The
    /// cell holds, for each type binder in order, the witness's type record
    /// and then a member-table pointer for each trait its bound brings
    /// ([`super::cell_bounds`]), as the shared ABI passes a type
    /// parameter's; the body follows it.
    Any {
        binders: Vec<Vec<(String, Vec<RTy>)>>,
        cell: Vec<RTy>,
        body: Box<RTy>,
    },
}

impl RTy {
    pub(crate) fn unit() -> RTy {
        RTy::Tuple(vec![])
    }

    pub(crate) fn is_runtime(&self) -> bool {
        !matches!(self, RTy::Erased)
    }
}

impl fmt::Display for RTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = |f: &mut fmt::Formatter<'_>, ts: &[RTy]| -> fmt::Result {
            for (i, t) in ts.iter().enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                write!(f, "{t}")?;
            }
            Ok(())
        };
        match self {
            RTy::Int { bits, signed } => write!(f, "{}{bits}", if *signed { "i" } else { "u" }),
            RTy::Bool => f.write_str("bool"),
            RTy::Char => f.write_str("char"),
            RTy::Float(w) => write!(f, "f{w}"),
            RTy::Ptr(t) => write!(f, "Ptr<{t}>"),
            RTy::Array(t, n) => write!(f, "[{t}; {n}]"),
            RTy::Slice(t) => write!(f, "[{t}]"),
            RTy::Str => f.write_str("str"),
            RTy::Tuple(ts) => {
                f.write_str("(")?;
                list(f, ts)?;
                if ts.len() == 1 {
                    f.write_str(",")?;
                }
                f.write_str(")")
            }
            RTy::Named { name, args } => {
                f.write_str(name)?;
                if !args.is_empty() {
                    f.write_str("<")?;
                    list(f, args)?;
                    f.write_str(">")?;
                }
                Ok(())
            }
            RTy::FnPtr(ps, r) => {
                f.write_str("fn(")?;
                for (i, (m, t)) in ps.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    match m {
                        crate::Mode::Value => {}
                        crate::Mode::Shared => f.write_str("&")?,
                        crate::Mode::Mutable => f.write_str("&mut ")?,
                    }
                    write!(f, "{t}")?;
                }
                write!(f, ") -> {r}")
            }
            RTy::Never => f.write_str("!"),
            RTy::Erased => f.write_str("_"),
            RTy::Table(t) => write!(f, "table {t}"),
            RTy::Record(n) => write!(f, "record {n}"),
            RTy::Hidden(d, i) => write!(f, "%{d}.{i}"),
            RTy::Any { binders, body, .. } => {
                f.write_str("Any<|")?;
                for (k, b) in binders.iter().enumerate() {
                    if k > 0 {
                        f.write_str("; ")?;
                    }
                    for (j, (i, args)) in b.iter().enumerate() {
                        if j > 0 {
                            f.write_str(" + ")?;
                        }
                        f.write_str(i)?;
                        if !args.is_empty() {
                            f.write_str("<")?;
                            list(f, args)?;
                            f.write_str(">")?;
                        }
                    }
                }
                write!(f, "| {body}>")
            }
        }
    }
}

/// The type parameters of the item being lowered, bound to closed types.
pub(crate) type Subst = Vec<(String, Ty)>;

pub(crate) fn bind(params: &[TyParam], args: &[Ty]) -> Result<Subst> {
    if params.len() != args.len() {
        return Err(unsupported("a type argument list of the wrong length"));
    }
    Ok(params
        .iter()
        .map(|p| p.name.clone())
        .zip(args.iter().cloned())
        .collect())
}

impl Cx<'_> {
    /// `t` with the type parameters of `s` replaced and every associated type
    /// of a concrete receiver normalized; still a core type.
    pub(crate) fn close(&self, t: &Ty, s: &Subst) -> Ty {
        self.norm(&t.subst_types(s))
    }

    /// The implementation-given type for each associated type of a concrete
    /// receiver (`Kernel::norm_ty`, without the logic the kernel carries).
    fn norm(&self, t: &Ty) -> Ty {
        let all = |ts: &[Ty]| ts.iter().map(|t| self.norm(t)).collect::<Vec<_>>();
        match t {
            Ty::Ptr { target } => Ty::Ptr {
                target: Box::new(self.norm(target)),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: Box::new(self.norm(elem)),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: Box::new(self.norm(elem)),
            },
            Ty::Tuple { elems } => Ty::Tuple { elems: all(elems) },
            Ty::Named {
                name,
                args,
                indices,
            } => Ty::Named {
                name: name.clone(),
                args: all(args),
                indices: indices.clone(),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(params),
                ret: Box::new(self.norm(ret)),
            },
            Ty::ExternFn { params, ret } => Ty::ExternFn {
                params: all(params),
                ret: Box::new(self.norm(ret)),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => {
                let ts = all(args);
                let given = ts.split_first().and_then(|(recv, rest)| {
                    let (i, s) = self.impl_at(recv, r#trait, rest)?;
                    c::kernel::lookup(&i.assoc_tys, name.as_str()).map(|u| u.subst_types(&s))
                });
                match given {
                    Some(u) => self.norm(&u),
                    None => Ty::Assoc {
                        r#trait: r#trait.clone(),
                        name: name.clone(),
                        args: ts,
                        indices: indices.clone(),
                    },
                }
            }
            _ => t.clone(),
        }
    }

    /// The one implementation of `i` at the concrete receiver and
    /// arguments, with the types its parameters take there, as the checker
    /// finds it (`Kernel::impl_at`).
    pub(crate) fn impl_at(
        &self,
        recv: &Ty,
        i: &str,
        args: &[Ty],
    ) -> Option<(&c::Impl, Vec<(String, Ty)>)> {
        c::kernel::Impls {
            program: self.p,
            scope: &[],
        }
        .impl_at_types(recv, i, args)
    }

    /// Core's classes over the program's declarations, at closed types.
    pub(crate) fn classes(&self) -> c::kernel::Classes<'_> {
        c::kernel::Classes {
            structs: &self.p.structs,
            enums: &self.p.enums,
            scope: &[],
            norm: &|t: &Ty| t.clone(),
        }
    }

    /// The runtime type of a closed, normalized core type.
    pub(crate) fn rty(&self, t: &Ty) -> Result<RTy> {
        let all = |ts: &[Ty]| ts.iter().map(|t| self.rty(t)).collect::<Result<Vec<_>>>();
        Ok(match t {
            Ty::Int { width, signed, .. } => RTy::Int {
                bits: *width,
                signed: *signed,
            },
            Ty::Bool => RTy::Bool,
            Ty::Char => RTy::Char,
            Ty::Float { width } => RTy::Float(*width),
            Ty::Ptr { target } => RTy::Ptr(Box::new(self.rty(target)?)),
            Ty::Array { elem, len } => match len {
                Len::Lit { n } => RTy::Array(Box::new(self.rty(elem)?), *n),
                Len::Param { .. } => {
                    return Err(unsupported("an array whose length is a parameter"));
                }
            },
            Ty::Slice { elem } => RTy::Slice(Box::new(self.rty(elem)?)),
            Ty::Str => RTy::Str,
            Ty::Tuple { elems } => RTy::Tuple(all(elems)?),
            Ty::Named { name, args, .. } => {
                if !self.structs.contains_key(name.as_str())
                    && !self.enums.contains_key(name.as_str())
                {
                    return Err(unsupported("a named type that is not a struct or an enum"));
                }
                RTy::Named {
                    name: name.clone(),
                    args: all(args)?,
                }
            }
            Ty::FnPtr { modes, params, ret } => RTy::FnPtr(
                modes
                    .iter()
                    .map(|m| super::link::mode(*m))
                    .zip(all(params)?)
                    .collect(),
                Box::new(self.rty(ret)?),
            ),
            Ty::ExternFn { .. } => return Err(unsupported("a C function pointer")),
            Ty::Assoc { .. } => {
                return Err(unsupported("an associated type with no implementation"));
            }
            Ty::Never => RTy::Never,
            Ty::Param { name } => match c::any_binder_parts(name) {
                Some((d, i)) => RTy::Hidden(d, i),
                None => return Err(unsupported("an unsubstituted type parameter")),
            },
            Ty::Any { binders, body, .. } => {
                let mut bounds = vec![];
                let mut cell = vec![];
                for (i, binder) in binders.iter().enumerate() {
                    let bs = &binder.bounds;
                    let mut b = vec![];
                    for bound in bs {
                        b.push((bound.r#trait.clone(), all(&bound.args)?));
                    }
                    bounds.push(b);
                    cell.push(super::body::byte_ptr());
                    for r in super::cell_bounds(self, bs, i) {
                        cell.push(RTy::Ptr(Box::new(RTy::Table(r.r#trait))));
                    }
                }
                RTy::Any {
                    binders: bounds,
                    cell,
                    body: Box::new(self.rty(body)?),
                }
            }
            Ty::Logical { .. } => RTy::Erased,
        })
    }

    /// The fields of a struct type, as closed core types, in declaration order.
    pub(crate) fn struct_fields(&self, t: &Ty) -> Result<Vec<(String, Ty)>> {
        let Ty::Named { name, args, .. } = t else {
            return Err(unsupported("a field of a value that is not a struct"));
        };
        let d = self
            .structs
            .get(name.as_str())
            .ok_or_else(|| unsupported("a field of a value that is not a struct"))?;
        let s = bind(&d.type_params, args)?;
        Ok(d.fields
            .iter()
            .map(|(f, ft)| (f.clone(), self.close(ft, &s)))
            .collect())
    }

    /// The variants of an enum type, each with its payload as closed types.
    pub(crate) fn enum_variants(&self, t: &Ty) -> Result<Vec<(String, Vec<Ty>)>> {
        let Ty::Named { name, args, .. } = t else {
            return Err(unsupported("a variant of a value that is not an enum"));
        };
        let d = self
            .enums
            .get(name.as_str())
            .ok_or_else(|| unsupported("a variant of a value that is not an enum"))?;
        let s = bind(&d.type_params, args)?;
        Ok(d.variants
            .iter()
            .map(|(v, ts)| (v.clone(), ts.iter().map(|t| self.close(t, &s)).collect()))
            .collect())
    }
}
