//! Runtime types of chapter 13 Core.
//!
//! A [`RTy`] is a closed, normalized core type with everything erasure
//! ignores taken out: logical indices are dropped, an associated type is
//! replaced by the type its implementation gives, and a logical type or a
//! type declared `Phantom` is [`RTy::Erased`]. Two core types with one `RTy` have one runtime
//! representation, so `RTy` is the key under which types, struct and enum
//! instances and function instances are interned. Distinct keys may share a
//! layout. Target-sized integers retain their identity until dispatch is fixed.

use proverb_core::chapter13::lookup::declared;
use proverb_core::chapter13::{self as c, Len, Ty, TyParam};
use std::fmt;

use super::mentions::Visit;
use super::{Cx, unsupported};
use crate::Result;

/// Search the runtime type structure without following erased logical
/// indices or expanding nominal definitions.
pub(super) fn any_component(t: &Ty, test: &impl Fn(&Ty) -> bool) -> bool {
    let visit = |u: &Ty| any_component(u, test);
    test(t)
        || match t {
            Ty::Ptr { target } => visit(target),
            Ty::Array { elem, .. } | Ty::Slice { elem } => visit(elem),
            Ty::Tuple { elems, .. } => elems.iter().any(visit),
            Ty::Named { args, .. } | Ty::Assoc { args, .. } => args.iter().any(visit),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
                params.iter().any(visit) || visit(ret)
            }
            _ => false,
        }
}

/// The names of the declarations in a type, apart from those in its logic:
/// that has no run-time effect.
pub(super) fn names(t: &Ty, each: Visit<'_>) {
    match t {
        Ty::Named { name, args, .. } => {
            each(name);
            args.iter().for_each(|t| names(t, each));
        }
        Ty::Assoc { r#trait, args, .. } => {
            each(r#trait);
            args.iter().for_each(|t| names(t, each));
        }
        Ty::Any { binders, body, .. } => {
            names(body, each);
            for (name, args) in binders.iter().flat_map(|(bounds, _)| bounds) {
                each(name);
                args.iter().for_each(|t| names(t, each));
            }
        }
        Ty::Tuple { elems, .. } => elems.iter().for_each(|t| names(t, each)),
        Ty::Ptr { target: t } | Ty::Array { elem: t, .. } | Ty::Slice { elem: t } => {
            names(t, each);
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            params.iter().for_each(|t| names(t, each));
            names(ret, each);
        }
        Ty::Int { .. }
        | Ty::Bool
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Str
        | Ty::Never
        | Ty::Param { .. }
        | Ty::Logical { .. } => {}
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize)]
pub enum RTy {
    Int {
        bits: u32,
        signed: bool,
    },
    /// Kept distinct through dispatch and reconstruction. Only the IR
    /// interner shares the concrete integer layout.
    Size {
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
    /// Concrete payload and the ordered member tables per hidden type.
    Package(Box<RTy>, Vec<Vec<String>>),
}

impl RTy {
    pub(crate) fn unit() -> RTy {
        RTy::Tuple(vec![])
    }

    /// The names of the declarations in it: structs, enums and traits.
    pub(super) fn names(&self, each: Visit<'_>) {
        match self {
            RTy::Named { name, args } => {
                each(name);
                args.iter().for_each(|t| t.names(each));
            }
            RTy::Table(name) => each(name),
            RTy::Package(t, groups) => {
                t.names(each);
                groups.iter().flatten().for_each(|name| each(name));
            }
            RTy::Tuple(ts) => ts.iter().for_each(|t| t.names(each)),
            RTy::Ptr(t) | RTy::Array(t, _) | RTy::Slice(t) => t.names(each),
            RTy::FnPtr(ps, r) => {
                ps.iter().for_each(|p| p.1.names(each));
                r.names(each);
            }
            RTy::Int { .. }
            | RTy::Size { .. }
            | RTy::Bool
            | RTy::Char
            | RTy::Float(_)
            | RTy::Str
            | RTy::Never
            | RTy::Erased
            | RTy::Record(_) => {}
        }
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
            RTy::Size { signed, .. } => f.write_str(if *signed { "isize" } else { "usize" }),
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
            RTy::Package(payload, groups) => {
                let bounds = groups
                    .iter()
                    .map(|group| group.join("+"))
                    .collect::<Vec<_>>();
                write!(f, "Any<|{}| {payload}>", bounds.join(", "))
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
        self.close_in(t, s, &[])
    }

    /// [`Cx::close`] under the type parameters `scope`, whose bounds may
    /// fix their associated types.
    pub(crate) fn close_in(&self, t: &Ty, s: &Subst, scope: &[c::TyParam]) -> Ty {
        self.norm(&t.subst_types(s), scope, &[])
    }

    /// The implementation-given type for each associated type of a concrete
    /// receiver, and for one of a type parameter the type a bound in
    /// `scope` fixes, `seen` the projections being replaced now
    /// (`Kernel::norm_ty`, without the logic the kernel carries).
    fn norm(&self, t: &Ty, scope: &[c::TyParam], seen: &[Ty]) -> Ty {
        let all = |ts: &[Ty]| {
            ts.iter()
                .map(|t| self.norm(t, scope, seen))
                .collect::<Vec<_>>()
        };
        match t {
            Ty::Ptr { target } => Ty::Ptr {
                target: Box::new(self.norm(target, scope, seen)),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: Box::new(self.norm(elem, scope, seen)),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: Box::new(self.norm(elem, scope, seen)),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(elems),
                proofs: proofs.clone(),
            },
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
                ret: Box::new(self.norm(ret, scope, seen)),
            },
            Ty::ExternFn { params, ret } => Ty::ExternFn {
                params: all(params),
                ret: Box::new(self.norm(ret, scope, seen)),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => {
                let ts = all(args);
                let kept = Ty::Assoc {
                    r#trait: r#trait.clone(),
                    name: name.clone(),
                    args: ts.clone(),
                    indices: indices.clone(),
                };
                match ts.split_first() {
                    None => kept,
                    Some((recv @ Ty::Param { name: a }, rest)) => {
                        // a binding that leads back to a projection being
                        // replaced leaves it as written, so normalizing ends
                        if seen.contains(&kept) {
                            return kept;
                        }
                        let seen: Vec<Ty> = seen.iter().cloned().chain([kept.clone()]).collect();
                        let impls = c::kernel::Impls::new(self.p, scope);
                        let fixed = scope
                            .iter()
                            .filter(|q| &q.name == a)
                            .flat_map(|q| q.bounds.iter())
                            .flat_map(|b| impls.closure_types(recv, b))
                            .find_map(|c| {
                                let same = c.r#trait == *r#trait
                                    && c.args.len() == rest.len()
                                    && c.args
                                        .iter()
                                        .zip(rest)
                                        .all(|(x, y)| &self.norm(x, scope, &seen) == y);
                                if same {
                                    c::kernel::lookup(&c.bindings, name.as_str()).cloned()
                                } else {
                                    None
                                }
                            });
                        match fixed {
                            Some(u) => self.norm(&u, scope, &seen),
                            None => kept,
                        }
                    }
                    Some((Ty::Tuple { elems, proofs }, rest))
                        if proofs.is_empty() && self.tuple_scope(r#trait, elems, rest, scope) =>
                    {
                        // `gen.scope.tuple`: component by component; the
                        // indices are erased
                        let part = |u: &Ty| {
                            let a = Ty::Assoc {
                                r#trait: r#trait.clone(),
                                name: name.clone(),
                                args: vec![u.clone()],
                                indices: indices.clone(),
                            };
                            self.norm(&a, scope, seen)
                        };
                        match name.as_str() {
                            "Key" | "Inside" | "Held" => {
                                Ty::tuple(elems.iter().map(part).collect())
                            }
                            _ => kept,
                        }
                    }
                    Some((recv, rest)) => {
                        let given = self.impl_at(recv, r#trait, rest).and_then(|(i, s)| {
                            c::kernel::lookup(&i.assoc_tys, name.as_str())
                                .map(|u| u.subst_types(&s))
                        });
                        match given {
                            Some(u) => self.norm(&u, scope, seen),
                            None => kept,
                        }
                    }
                }
            }
            _ => t.clone(),
        }
    }

    /// The built-in implementation of `Scope` covers the tuple at `i`
    /// (`gen.scope.tuple`): two or more components, each a scope.
    fn tuple_scope(&self, i: &str, elems: &[Ty], args: &[Ty], scope: &[c::TyParam]) -> bool {
        let impls = c::kernel::Impls::new(self.p, scope);
        impls.tuple_scope(i, elems, args) && elems.iter().all(|u| impls.implements_types(u, i, &[]))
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
        c::kernel::Impls::new(self.p, &[]).impl_at_types(recv, i, args)
    }

    /// Core's classes over the program's declarations, at closed types.
    pub(crate) fn classes(&self) -> c::kernel::Classes<'_> {
        c::kernel::Classes {
            structs: &self.p.structs,
            enums: &self.p.enums,
            traits: &self.p.traits,
            scope: &[],
            norm: &|t: &Ty| t.clone(),
        }
    }

    /// In the order of the shared ABI, including supertraits. Table
    /// names suffice only where the bounds have no type arguments.
    pub(super) fn package_groups(&self, binders: &[c::AnyBinder]) -> Result<Vec<Vec<String>>> {
        c::any::in_any(&[], binders)
            .iter()
            .map(|p| {
                super::bound_refs(self, p)
                    .into_iter()
                    .map(|bound| {
                        if !bound.args.is_empty() {
                            return Err(unsupported("a trait value"));
                        }
                        Ok(bound.r#trait)
                    })
                    .collect()
            })
            .collect()
    }

    /// The runtime type of a closed, normalized core type.
    pub(crate) fn rty(&self, t: &Ty) -> Result<RTy> {
        let all = |ts: &[Ty]| ts.iter().map(|t| self.rty(t)).collect::<Result<Vec<_>>>();
        Ok(match t {
            Ty::Int {
                width,
                signed,
                size: true,
            } => RTy::Size {
                bits: *width,
                signed: *signed,
            },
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
            Ty::Tuple { elems, .. } => RTy::Tuple(all(elems)?),
            Ty::Named { name, args, .. } => {
                let phantom = match (
                    declared(&self.p.structs, name),
                    declared(&self.p.enums, name),
                ) {
                    (Some(d), _) => d.phantom,
                    (None, Some(d)) => d.phantom,
                    (None, None) => {
                        return Err(unsupported("a named type that is not a struct or an enum"));
                    }
                };
                // `erase.phantom`: a type declared Phantom, which the
                // checker verified holds only Phantom parts, has no
                // runtime representation
                if phantom {
                    return Ok(RTy::Erased);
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
            Ty::Param { .. } => return Err(unsupported("an unsubstituted type parameter")),
            // Logical trait values carry permissions only (core.any.held).
            Ty::Any { .. } if t.is_logical() => RTy::Erased,
            Ty::Any { binders, body, .. } => {
                RTy::Package(Box::new(self.rty(body)?), self.package_groups(binders)?)
            }
            Ty::Logical { .. } => RTy::Erased,
        })
    }

    /// The fields of a struct type, as closed core types, in declaration order.
    pub(crate) fn struct_fields(&self, t: &Ty) -> Result<Vec<(String, Ty)>> {
        let Ty::Named { name, args, .. } = t else {
            return Err(unsupported("a field of a value that is not a struct"));
        };
        let d = declared(&self.p.structs, name)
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
        let d = declared(&self.p.enums, name)
            .ok_or_else(|| unsupported("a variant of a value that is not an enum"))?;
        let s = bind(&d.type_params, args)?;
        Ok(d.variants
            .iter()
            .map(|(v, ts)| (v.clone(), ts.iter().map(|t| self.close(t, &s)).collect()))
            .collect())
    }
}
