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
use proverb_core::chapter13::{self as c, Len, List, Ty, TyParam};
use proverb_core::intern::{Interned, Interner, Name};
use std::borrow::Cow;
use std::fmt;
use std::ops::Deref;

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
        Ty::Named {
            name,
            args,
            evidence,
            ..
        }
        | Ty::Assoc {
            r#trait: name,
            args,
            evidence,
            ..
        } => {
            each(name);
            args.iter().for_each(|t| names(t, each));
            evidence.0.iter().for_each(|e| evidence_names(e, each));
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

/// The names of the implementations in evidence, and of the declarations in
/// its types.
pub(super) fn evidence_names(e: &c::Ev, each: Visit<'_>) {
    match e {
        c::Ev::Impl {
            name, types, reqs, ..
        } => {
            each(name);
            types.iter().for_each(|t| names(t, each));
            reqs.iter().for_each(|e| evidence_names(e, each));
        }
        c::Ev::Bound { recv, .. } => names(recv, each),
    }
}

/// Equal ones are the same allocation ([`Interner`]), so that a program with
/// many functions at the same types compares and copies pointers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, serde::Serialize)]
pub struct RTy(Interned<RTyKind>);

static TYPES: Interner<RTyKind> = Interner::new();

#[derive(Debug, PartialEq, Eq, Hash, serde::Serialize)]
pub enum RTyKind {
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
    Ptr(RTy),
    Array(RTy, u64),
    Slice(RTy),
    Str,
    Tuple(Vec<RTy>),
    /// A struct or enum declared in the program, at its type arguments.
    Named {
        name: Name,
        args: Vec<RTy>,
    },
    FnPtr(Vec<(crate::Mode, RTy)>, RTy),
    /// `!`: no value exists, so any representation serves; it is `()`.
    Never,
    /// A logical type: nothing at run time.
    Erased,
    /// The member table of a trait: a function pointer per runtime member,
    /// of the shared ABI (`body::thunk_abi`).
    Table(Name),
    /// A type record, a type argument's witness in the shared ABI: its size,
    /// its alignment, its drop `fn(*u8 record, *u8 value)` and the records
    /// of `n` type arguments (issues/witness-table-dictionaries.md, R1).
    Record(usize),
    /// Concrete payload and the ordered member tables per hidden type.
    Package(RTy, Vec<Vec<Name>>),
}

impl From<RTyKind> for RTy {
    fn from(kind: RTyKind) -> Self {
        Self(TYPES.intern(kind))
    }
}

impl Deref for RTy {
    type Target = RTyKind;
    fn deref(&self) -> &RTyKind {
        &self.0
    }
}

impl fmt::Debug for RTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl RTy {
    pub(crate) fn unit() -> RTy {
        RTy::tuple(vec![])
    }

    pub(crate) fn bool() -> RTy {
        RTyKind::Bool.into()
    }

    pub(crate) fn str() -> RTy {
        RTyKind::Str.into()
    }

    pub(crate) fn int(bits: u32, signed: bool) -> RTy {
        RTyKind::Int { bits, signed }.into()
    }

    pub(crate) fn size(bits: u32, signed: bool) -> RTy {
        RTyKind::Size { bits, signed }.into()
    }

    pub(crate) fn ptr(target: RTy) -> RTy {
        RTyKind::Ptr(target).into()
    }

    pub(crate) fn array(element: RTy, len: u64) -> RTy {
        RTyKind::Array(element, len).into()
    }

    pub(crate) fn slice(element: RTy) -> RTy {
        RTyKind::Slice(element).into()
    }

    pub(crate) fn tuple(parts: Vec<RTy>) -> RTy {
        RTyKind::Tuple(parts).into()
    }

    pub(crate) fn fn_ptr(params: Vec<(crate::Mode, RTy)>, result: RTy) -> RTy {
        RTyKind::FnPtr(params, result).into()
    }

    pub(crate) fn table(r#trait: &str) -> RTy {
        RTyKind::Table(r#trait.into()).into()
    }

    pub(crate) fn record(arguments: usize) -> RTy {
        RTyKind::Record(arguments).into()
    }

    pub(crate) fn is_runtime(&self) -> bool {
        !matches!(**self, RTyKind::Erased)
    }

    /// The names of the declarations in it: structs, enums and traits.
    pub(super) fn names(&self, each: Visit<'_>) {
        match &**self {
            RTyKind::Named { name, args } => {
                each(name);
                args.iter().for_each(|t| t.names(each));
            }
            RTyKind::Table(name) => each(name),
            RTyKind::Package(t, groups) => {
                t.names(each);
                groups.iter().flatten().for_each(|name| each(name));
            }
            RTyKind::Tuple(ts) => ts.iter().for_each(|t| t.names(each)),
            RTyKind::Ptr(t) | RTyKind::Array(t, _) | RTyKind::Slice(t) => t.names(each),
            RTyKind::FnPtr(ps, r) => {
                ps.iter().for_each(|p| p.1.names(each));
                r.names(each);
            }
            RTyKind::Int { .. }
            | RTyKind::Size { .. }
            | RTyKind::Bool
            | RTyKind::Char
            | RTyKind::Float(_)
            | RTyKind::Str
            | RTyKind::Never
            | RTyKind::Erased
            | RTyKind::Record(_) => {}
        }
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
        match &**self {
            RTyKind::Int { bits, signed } => write!(f, "{}{bits}", if *signed { "i" } else { "u" }),
            RTyKind::Size { signed, .. } => f.write_str(if *signed { "isize" } else { "usize" }),
            RTyKind::Bool => f.write_str("bool"),
            RTyKind::Char => f.write_str("char"),
            RTyKind::Float(w) => write!(f, "f{w}"),
            RTyKind::Ptr(t) => write!(f, "Ptr<{t}>"),
            RTyKind::Array(t, n) => write!(f, "[{t}; {n}]"),
            RTyKind::Slice(t) => write!(f, "[{t}]"),
            RTyKind::Str => f.write_str("str"),
            RTyKind::Tuple(ts) => {
                f.write_str("(")?;
                list(f, ts)?;
                if ts.len() == 1 {
                    f.write_str(",")?;
                }
                f.write_str(")")
            }
            RTyKind::Named { name, args } => {
                f.write_str(name)?;
                if !args.is_empty() {
                    f.write_str("<")?;
                    list(f, args)?;
                    f.write_str(">")?;
                }
                Ok(())
            }
            RTyKind::FnPtr(ps, r) => {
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
            RTyKind::Never => f.write_str("!"),
            RTyKind::Erased => f.write_str("_"),
            RTyKind::Table(t) => write!(f, "table {t}"),
            RTyKind::Record(n) => write!(f, "record {n}"),
            RTyKind::Package(payload, groups) => {
                let bounds = groups
                    .iter()
                    .map(|group| {
                        let group: Vec<&str> = group.iter().map(|name| &**name).collect();
                        group.join("+")
                    })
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

/// The evidence for the bounds of each type parameter of the item being
/// lowered, at the type [`Subst`] gives it (`core.check.evidence`).
pub(crate) type EvSubst = Vec<(String, Vec<c::Ev>)>;

/// Whether a type has no part that replacing type parameters or normalizing
/// can change: a parameter, an associated type or a trait value type.
fn concrete(t: &Ty) -> bool {
    match t {
        Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Float { .. } | Ty::Str | Ty::Never => true,
        Ty::Ptr { target: t } | Ty::Slice { elem: t } => concrete(t),
        Ty::Array { elem, len } => len.param().is_none() && concrete(elem),
        Ty::Tuple { elems, .. } => elems.iter().all(concrete),
        Ty::Named { args, evidence, .. } => {
            args.iter().all(concrete) && evidence.0.iter().all(concrete_evidence)
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            params.iter().all(concrete) && concrete(ret)
        }
        Ty::Assoc { .. } | Ty::Param { .. } | Ty::Logical { .. } | Ty::Any { .. } => false,
    }
}

fn concrete_evidence(e: &c::Ev) -> bool {
    match e {
        // replacing gives an index that is a length its key ([`Cx::ev_types`])
        c::Ev::Impl {
            types,
            indices,
            reqs,
            ..
        } => indices.is_empty() && types.iter().all(concrete) && reqs.iter().all(concrete_evidence),
        c::Ev::Bound { .. } => false,
    }
}

/// The parameters of a signature that are the length of an array in one of
/// its types, at any depth, each with such a length (`lengthParams`). They
/// fix the layout, so an instance is keyed by them. No other logical index
/// changes a runtime type.
pub(super) fn length_params(sig: &c::FnSig) -> Vec<(&str, Len)> {
    lengths(&sig.generic, sig.types())
        .into_iter()
        .map(|(i, n)| (sig.generic[i].0.as_str(), n))
        .collect()
}

/// The `params` that are the length of an array in `types`, at any depth, by
/// position, each with such a length.
fn lengths<'t, T>(
    params: &[(String, T)],
    types: impl IntoIterator<Item = &'t Ty>,
) -> Vec<(usize, Len)> {
    if params.is_empty() {
        return vec![];
    }
    let mut used: Vec<Option<Len>> = vec![None; params.len()];
    for t in types {
        t.all_lens(&mut |n| {
            if let Some(i) = params.iter().position(|(x, _)| n.param() == Some(x)) {
                used[i].get_or_insert_with(|| n.clone());
            }
            true
        });
    }
    let by_position = used.into_iter().enumerate();
    by_position.filter_map(|(i, n)| Some((i, n?))).collect()
}

/// The indices of an implementation that are the length of an array in its
/// type, arguments or associated types, by position, each with such a length.
fn impl_lengths(m: &c::Impl) -> Vec<(usize, Len)> {
    let written = m.assoc_tys.iter().map(|a| &a.1);
    lengths(
        &m.indices,
        std::iter::once(&m.ty).chain(&m.args).chain(written),
    )
}

/// The instance argument that gives a length parameter the length `len`: an
/// array type of that length, of which only the length is read.
pub(super) fn length_key(len: Len) -> Ty {
    Ty::Array {
        elem: Box::new(Ty::unit()),
        len,
    }
}

/// `t` with the type and length parameters of `s` replaced, a length by
/// that of its [`length_key`].
fn replace(t: &Ty, s: &Subst) -> Ty {
    t.subst_types_lens(
        s,
        &|n| match n.param().and_then(|x| c::kernel::lookup(s, x)) {
            Some(Ty::Array { len, .. }) => len.clone(),
            _ => n.clone(),
        },
    )
}

impl<'p> Cx<'p> {
    /// `t` with the type and length parameters of `s` replaced and every
    /// associated type
    /// of a concrete receiver normalized; still a core type.
    pub(crate) fn close(&self, t: &Ty, s: &Subst) -> Ty {
        self.close_in(t, s, &[])
    }

    /// [`Cx::close`] under the type parameters `scope`, whose bounds may
    /// fix their associated types.
    pub(crate) fn close_in(&self, t: &Ty, s: &Subst, scope: &[c::TyParam]) -> Ty {
        if concrete(t) {
            debug_assert!(c::exactly(|| *t == self.norm(&replace(t, s), scope, &[])));
            return t.clone();
        }
        self.norm(&replace(t, s), scope, &[])
    }

    pub(crate) fn impls(&self) -> c::kernel::Impls<'_, '_> {
        c::kernel::Impls::new(self.p, &[])
    }

    /// `t` with the type parameters `params` replaced as `s` says, each
    /// carrying the evidence `evs` gives its bounds, then normalized under
    /// `scope` (Erase.lean `closeTy`). Only
    /// types are replaced: erasure makes no term, and indices are erased.
    pub(crate) fn close_ev(
        &self,
        t: &Ty,
        s: &Subst,
        evs: &EvSubst,
        params: &[c::TyParam],
        scope: &[c::TyParam],
    ) -> Ty {
        if concrete(t) {
            debug_assert!(c::exactly(|| {
                *t == self.norm(&self.subst_ty_ev(t, s, evs, params), scope, &[])
            }));
            return t.clone();
        }
        self.norm(&self.subst_ty_ev(t, s, evs, params), scope, &[])
    }

    /// [`Cx::close_ev`] before it normalizes
    /// (`Kernel.Program.substTyEv`).
    fn subst_ty_ev(&self, t: &Ty, s: &Subst, evs: &EvSubst, params: &[c::TyParam]) -> Ty {
        let t = self
            .impls()
            .annotate_ev(&mut |u| self.norm(u, params, &[]), params, evs, t)
            .map_ev(&mut (), &mut |_, e| {
                self.subst_ev(s, evs, params, e)
                    .unwrap_or_else(|| e.clone())
            });
        replace(&t, s)
    }

    /// Evidence with the type parameters of `s` replaced, a bound of one
    /// becoming the evidence `evs` gives it, followed along the bound's
    /// path (`Kernel.Program.substEv`, types only as in [`Cx::close_ev`]).
    /// `None` where a replaced parameter has no evidence for the bound.
    pub(crate) fn subst_ev(
        &self,
        s: &Subst,
        evs: &EvSubst,
        params: &[c::TyParam],
        e: &c::Ev,
    ) -> Option<c::Ev> {
        match e {
            c::Ev::Impl {
                name,
                types,
                indices,
                reqs,
            } => Some(c::Ev::Impl {
                name: name.clone(),
                // An associated type left as it is would hold this evidence's
                // evidence, and that of the next call twice as much.
                types: self
                    .ev_types(name, types, indices)
                    .iter()
                    .map(|t| self.close_ev(t, s, evs, params, &[]))
                    .collect(),
                indices: indices.clone(),
                reqs: reqs
                    .iter()
                    .map(|r| self.subst_ev(s, evs, params, r))
                    .collect::<Option<Vec<_>>>()?
                    .into(),
            }),
            c::Ev::Bound {
                recv: Ty::Param { name: a },
                k,
                via,
            } => {
                if c::kernel::lookup(s, a.as_str()).is_none() {
                    return Some(e.clone());
                }
                let mut e = c::kernel::lookup(evs, a.as_str())?.get(*k)?.clone();
                for &j in via {
                    e = self.follow_ev(&e, j)?;
                }
                Some(e)
            }
            c::Ev::Bound { recv, k, via } => {
                let substituted = self.subst_ty_ev(recv, s, evs, params);
                let kept = c::Ev::Bound {
                    recv: substituted.clone(),
                    k: *k,
                    via: via.clone(),
                };
                // a bound on an associated type `<a as J>::N` of a replaced
                // parameter: what the implementation meeting `J` at `a`'s
                // type gives for it, followed along the bound's path
                // (Kernel.lean `Program.substEv`)
                let (
                    Ty::Assoc {
                        r#trait: j,
                        name: n,
                        args,
                        ..
                    },
                    Ty::Assoc { args: closed, .. },
                ) = (recv, &substituted)
                else {
                    return Some(kept);
                };
                let Some(Ty::Param { name: a }) = args.first() else {
                    return Some(kept);
                };
                let (Some(t), Some(js)) = (c::kernel::lookup(s, a.as_str()), closed.get(1..))
                else {
                    return Some(kept);
                };
                let impls = self.impls();
                let by_impl = c::kernel::lookup(evs, a.as_str())
                    .into_iter()
                    .flatten()
                    .find_map(|e| {
                        let (m, si, _) = self.named_impl(e)?;
                        let b = c::Bound {
                            r#trait: m.r#trait.clone(),
                            args: m.args.iter().map(|u| replace(u, &si)).collect(),
                            indices: List::new(),
                            bindings: List::new(),
                        };
                        let at = |c: &c::Bound| c.r#trait == *j && c.args[..] == js[..];
                        let (_, path) = impls.path_to(t, &[b], &mut { at })?;
                        let mut e = e.clone();
                        for step in path {
                            e = self.follow_ev(&e, step)?;
                        }
                        Some(e)
                    });
                let Some((m, si, ei)) = by_impl.as_ref().and_then(|e| self.named_impl(e)) else {
                    return Some(kept);
                };
                let given = c::kernel::lookup(&m.assoc_evidence, n.as_str())?.get(*k)?;
                let mut e = self.subst_ev(&si, &ei, &m.type_params, given)?;
                for &step in via {
                    e = self.follow_ev(&e, step)?;
                }
                Some(e)
            }
        }
    }

    /// The types evidence gives the parameters of the implementation
    /// `name`, then a [`length_key`] for each of its [`impl_lengths`]:
    /// erasure makes no term, so a length replaced in evidence is replaced
    /// in its key. Only closed evidence inside erasure has the keys. Core's
    /// check takes the parameters' types alone, and never sees it.
    fn ev_types<'t>(&self, name: &str, types: &'t [Ty], indices: &[c::Tm]) -> Cow<'t, [Ty]> {
        if indices.is_empty() {
            return Cow::Borrowed(types);
        }
        let Some(m) = self.impl_named(name) else {
            return Cow::Borrowed(types);
        };
        let lengths = self.impl_lengths(&m, types, indices);
        let given = types.iter().take(m.type_params.len()).cloned();
        Cow::Owned(given.chain(lengths.into_iter().map(|l| l.1)).collect())
    }

    /// The [`length_key`] of each index of `m` that is an array length
    /// ([`impl_lengths`]), where evidence gives `m` the arguments `types`
    /// and `indices`: the ones `types` ends with, if a substitution has
    /// put them there, or else what the indices say.
    pub(super) fn impl_lengths(&self, m: &c::Impl, types: &[Ty], indices: &[c::Tm]) -> Subst {
        if indices.is_empty() {
            return vec![];
        }
        let lengths = impl_lengths(m);
        let keys = &types[m.type_params.len().min(types.len())..];
        if keys.len() == lengths.len() {
            let names = lengths.iter().map(|(i, _)| m.indices[*i].0.clone());
            return names.zip(keys.iter().cloned()).collect();
        }
        let key = |(i, size): &(usize, Len)| {
            let len = size.at_index(self.st, *indices.get(*i)?)?;
            Some((m.indices[*i].0.clone(), length_key(len)))
        };
        lengths.iter().filter_map(key).collect()
    }

    /// The implementation the evidence names, the types its parameters
    /// take, and the evidence for their bounds.
    fn named_impl(&self, e: &c::Ev) -> Option<(Cow<'p, c::Impl>, Subst, EvSubst)> {
        let c::Ev::Impl {
            name,
            types,
            indices,
            reqs,
        } = e
        else {
            return None;
        };
        let m = self.impl_named(name)?;
        let mut s: Subst = m
            .type_params
            .iter()
            .map(|q| q.name.clone())
            .zip(types.iter().cloned())
            .collect();
        s.extend(self.impl_lengths(&m, types, indices));
        let evs = c::kernel::evidence_for(&m.type_params, reqs);
        Some((m, s, evs))
    }

    /// Evidence for the supertrait at position `j` of the trait `e` proves
    /// (`Kernel.Program.followEv`, types only).
    pub(crate) fn follow_ev(&self, e: &c::Ev, j: usize) -> Option<c::Ev> {
        if let c::Ev::Bound { recv, k, via } = e {
            return Some(c::Ev::Bound {
                recv: recv.clone(),
                k: *k,
                via: via.iter().copied().chain([j]).collect(),
            });
        }
        let (m, s, evs) = self.named_impl(e)?;
        self.subst_ev(&s, &evs, &m.type_params, m.supers.get(j)?)
    }

    /// The type the implementation evidence `e` names defines its
    /// associated type `n` as, at the evidence's types
    /// (`Kernel.Program.evAssoc`; the checker checked the evidence).
    fn ev_assoc(&self, e: &c::Ev, n: &str) -> Option<Ty> {
        let (m, s, evs) = self.named_impl(e)?;
        let d = c::kernel::lookup(&m.assoc_tys, n)?;
        Some(self.close_ev(d, &s, &evs, &m.type_params, &[]))
    }

    /// The evidence for the bound `b` that the type parameter `p` brings
    /// ([`super::bound_refs`], its arguments closed), from `es`, the
    /// evidence for its declared bounds: along the first path of
    /// supertraits to it (Erase.lean `broughtEv`).
    pub(crate) fn brought_ev(&self, p: &c::TyParam, es: &[c::Ev], b: &c::Bound) -> Option<c::Ev> {
        let me = Ty::Param {
            name: p.name.clone(),
        };
        let at =
            |c: &c::Bound| c.r#trait == b.r#trait && super::own_bound(self, c, &[]).args == b.args;
        let (k, via) = self.impls().path_to(&me, &p.bounds, &mut { at })?;
        let mut e = es.get(k)?.clone();
        for j in via {
            e = self.follow_ev(&e, j)?;
        }
        Some(e)
    }

    /// The implementation-given type for each associated type of a concrete
    /// receiver, and for one of a type parameter the type a bound in
    /// `scope` fixes, `seen` the projections being replaced now
    /// (`Kernel::norm_ty`, without the logic the kernel carries).
    pub(super) fn norm(&self, t: &Ty, scope: &[c::TyParam], seen: &[Ty]) -> Ty {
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
                elems: all(elems).into(),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: name.clone(),
                args: all(args).into(),
                indices: indices.clone(),
                evidence: evidence.clone(),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(params).into(),
                ret: Box::new(self.norm(ret, scope, seen)),
            },
            Ty::ExternFn { params, ret } => Ty::ExternFn {
                params: all(params).into(),
                ret: Box::new(self.norm(ret, scope, seen)),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => {
                let ts = all(args);
                let kept = Ty::Assoc {
                    r#trait: r#trait.clone(),
                    name: name.clone(),
                    args: ts.clone().into(),
                    indices: indices.clone(),
                    evidence: evidence.clone(),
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
                    // by the implementation its evidence names
                    Some(_) if matches!(evidence.0.first(), Some(c::Ev::Impl { .. })) => {
                        match self.ev_assoc(&evidence.0[0], name) {
                            Some(u) => self.norm(&u, scope, seen),
                            None => kept,
                        }
                    }
                    // a bound's, or one without evidence, stays as it is:
                    // no implementation is looked for
                    Some(_) => kept,
                }
            }
            _ => t.clone(),
        }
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
    /// The type parameters a trait value type's binders stand for.
    pub(super) fn any_params(&self, binders: &[c::AnyBinder]) -> Vec<c::TyParam> {
        c::any::in_any(&[], binders)
    }

    pub(super) fn package_groups(&self, binders: &[c::AnyBinder]) -> Result<Vec<Vec<Name>>> {
        self.any_params(binders)
            .iter()
            .map(|p| {
                super::bound_refs(self, p)
                    .into_iter()
                    .map(|bound| {
                        if !bound.args.is_empty() {
                            return Err(unsupported("a trait value"));
                        }
                        Ok(bound.r#trait.as_str().into())
                    })
                    .collect()
            })
            .collect()
    }

    /// The runtime type of a closed, normalized core type.
    pub(crate) fn rty(&self, t: &Ty) -> Result<RTy> {
        let all = |ts: &[Ty]| ts.iter().map(|t| self.rty(t)).collect::<Result<Vec<_>>>();
        Ok(RTy::from(match t {
            Ty::Int {
                width,
                signed,
                size: true,
            } => RTyKind::Size {
                bits: *width,
                signed: *signed,
            },
            Ty::Int { width, signed, .. } => RTyKind::Int {
                bits: *width,
                signed: *signed,
            },
            Ty::Bool => RTyKind::Bool,
            Ty::Char => RTyKind::Char,
            Ty::Float { width } => RTyKind::Float(*width),
            Ty::Ptr { target } => RTyKind::Ptr(self.rty(target)?),
            Ty::Array { elem, len } => match len {
                Len::Lit { n } => RTyKind::Array(self.rty(elem)?, *n),
                Len::Word { .. } | Len::Param { .. } => {
                    return Err(unsupported("an array whose length is a parameter"));
                }
            },
            Ty::Slice { elem } => RTyKind::Slice(self.rty(elem)?),
            Ty::Str => RTyKind::Str,
            Ty::Tuple { elems, .. } => RTyKind::Tuple(all(elems)?),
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
                    return Ok(RTyKind::Erased.into());
                }
                RTyKind::Named {
                    name: name.as_str().into(),
                    args: all(args)?,
                }
            }
            Ty::FnPtr { modes, params, ret } => RTyKind::FnPtr(
                modes
                    .iter()
                    .map(|m| super::link::mode(*m))
                    .zip(all(params)?)
                    .collect(),
                self.rty(ret)?,
            ),
            Ty::ExternFn { .. } => return Err(unsupported("a C function pointer")),
            Ty::Assoc { .. } => {
                return Err(unsupported("an associated type with no implementation"));
            }
            Ty::Never => RTyKind::Never,
            Ty::Param { .. } => return Err(unsupported("an unsubstituted type parameter")),
            // Logical trait values carry permissions only (core.any.held).
            Ty::Any { .. } if t.is_logical() => RTyKind::Erased,
            Ty::Any { binders, body, .. } => {
                RTyKind::Package(self.rty(body)?, self.package_groups(binders)?)
            }
            Ty::Logical { .. } => RTyKind::Erased,
        }))
    }

    /// Whether a place of this type is held as a descriptor, the address of
    /// its data and a length: a slice, text, or a struct around one of them.
    ///
    /// A descriptor lives in a slot of some function, and the slot may end
    /// before the data does. So a place leaves a function as its descriptor,
    /// by value, and never as the address of the slot. A copy is the same
    /// place only if the descriptor is all there is: a write to another
    /// field of the struct would be lost.
    pub(crate) fn descriptor(&self, t: &Ty) -> Result<bool> {
        let (name, args, evidence) = match t {
            Ty::Slice { .. } | Ty::Str => return Ok(true),
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => (name, args, evidence),
            _ => return Ok(false),
        };
        let Some(d) = declared(&self.p.structs, name).filter(|d| !d.phantom) else {
            return Ok(false);
        };
        let s = bind(&d.type_params, args)?;
        let evs = c::kernel::evidence_for(&d.type_params, &evidence.0);
        let close = |(_, t): &(String, Ty)| self.close_ev(t, &s, &evs, &d.type_params, &[]);
        let fields: Vec<Ty> = d.fields.iter().map(close).collect();
        let mut around = false;
        for t in &fields {
            around |= self.descriptor(t)?;
        }
        if around {
            let mut runtime = 0;
            for t in &fields {
                runtime += usize::from(self.rty(t)?.is_runtime());
            }
            if runtime != 1 {
                return Err(unsupported(
                    "a place that holds a slice next to other fields",
                ));
            }
        }
        Ok(around)
    }

    /// The fields of a struct type, as closed core types, in declaration order.
    pub(crate) fn struct_fields(&self, t: &Ty) -> Result<Vec<(String, Ty)>> {
        let Ty::Named {
            name,
            args,
            evidence,
            ..
        } = t
        else {
            return Err(unsupported("a field of a value that is not a struct"));
        };
        let d = declared(&self.p.structs, name)
            .ok_or_else(|| unsupported("a field of a value that is not a struct"))?;
        let s = bind(&d.type_params, args)?;
        let evs = c::kernel::evidence_for(&d.type_params, &evidence.0);
        d.fields
            .iter()
            .map(|(f, ft)| {
                let ty = self.close_ev(ft, &s, &evs, &d.type_params, &[]);
                // A reference carries the descriptor of its place.
                if matches!(
                    name.as_str(),
                    "std::lifetime::Ref" | "std::lifetime::RefMut"
                ) && f == "pointer"
                    && let Ty::Ptr { target } = &ty
                    && self.descriptor(target)?
                {
                    return Ok((f.clone(), (**target).clone()));
                }
                Ok((f.clone(), ty))
            })
            .collect()
    }

    /// The variants of an enum type, each with its payload as closed types.
    pub(crate) fn enum_variants(&self, t: &Ty) -> Result<Vec<(String, Vec<Ty>)>> {
        let Ty::Named {
            name,
            args,
            evidence,
            ..
        } = t
        else {
            return Err(unsupported("a variant of a value that is not an enum"));
        };
        let d = declared(&self.p.enums, name)
            .ok_or_else(|| unsupported("a variant of a value that is not an enum"))?;
        let s = bind(&d.type_params, args)?;
        let evs = c::kernel::evidence_for(&d.type_params, &evidence.0);
        let close = |t: &Ty| self.close_ev(t, &s, &evs, &d.type_params, &[]);
        Ok(d.variants
            .iter()
            .map(|(v, ts)| (v.clone(), ts.iter().map(close).collect()))
            .collect())
    }
}
