//! Runtime types of chapter 13 Core.
//!
//! A [`RTy`] is a closed, normalized core type with everything erasure
//! ignores taken out: logical indices are dropped, an associated type is
//! replaced by the type its implementation gives, and a logical type or a
//! type declared `Phantom` is [`RTy::Erased`]. Two core types with one `RTy` have one runtime
//! representation, so `RTy` is the key under which types, struct and enum
//! instances and function instances are interned. Distinct keys may share a
//! layout. Target-sized integers retain their identity until dispatch is fixed.

use proverb_core::chapter13::kernel::TypesOnly;
use proverb_core::chapter13::lookup::declared;
use proverb_core::chapter13::terms::{Terms, View};
use proverb_core::chapter13::{self as c, Len, List, LogicalTy, Ty, TyParam};
use proverb_core::intern::{FxSet, Interned, Interner, Name};
use std::borrow::Cow;
use std::cell::Cell;
use std::fmt;
use std::ops::Deref;

use super::link::too_large;
use super::mentions::Visit;
use super::{Cx, misaligned, unsupported};
use crate::Result;

/// Search the runtime type structure without following erased logical
/// indices or expanding nominal definitions.
pub(super) fn any_component(t: &Ty, test: &impl Fn(&Ty) -> bool) -> bool {
    let visit = |u: &Ty| any_component(u, test);
    test(t)
        || match t {
            Ty::Ptr { target } | Ty::Static { target } => visit(target),
            Ty::Array { elem, .. } | Ty::Slice { elem } => visit(elem),
            Ty::Tuple { elems, .. } => elems.iter().any(visit),
            Ty::Named { args, .. } | Ty::Assoc { args, .. } => args.iter().any(visit),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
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
            for b in binders.iter().flat_map(|(bounds, _)| bounds) {
                each(&b.0);
                b.types().for_each(|t| names(t, each));
            }
        }
        Ty::Tuple { elems, .. } => elems.iter().for_each(|t| names(t, each)),
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Array { elem: t, .. }
        | Ty::Slice { elem: t } => {
            names(t, each);
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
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
        | Ty::Const { .. }
        | Ty::Logical { .. } => {}
    }
}

/// An implementation at closed types, with those that meet its bounds: the
/// evidence of `core.check.evidence` without what has no run-time type.
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize)]
pub struct RImpl {
    name: Name,
    types: Vec<RTy>,
    reqs: Vec<RImpl>,
}

impl RImpl {
    fn names(&self, each: Visit<'_>) {
        each(&self.name);
        self.types.iter().for_each(|t| t.names(each));
        self.reqs.iter().for_each(|r| r.names(each));
    }

    /// The evidence it was recorded from: what is needed to lay a type out.
    pub(super) fn evidence(&self) -> c::Ev {
        c::Ev::Impl {
            name: self.name,
            types: self.types.iter().map(super::link::runtime_type).collect(),
            indices: Default::default(),
            reqs: RImpl::list(&self.reqs).into(),
        }
    }

    pub(super) fn list(impls: &[RImpl]) -> Vec<c::Ev> {
        impls.iter().map(RImpl::evidence).collect()
    }
}

impl std::fmt::Display for RImpl {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name)?;
        if !self.types.is_empty() || !self.reqs.is_empty() {
            f.write_str("<")?;
            for (i, t) in self.types.iter().enumerate() {
                write!(f, "{}{t}", if i == 0 { "" } else { ", " })?;
            }
            for (i, r) in self.reqs.iter().enumerate() {
                write!(f, "{}{r}", if i == 0 { "; " } else { ", " })?;
            }
            f.write_str(">")?;
        }
        Ok(())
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
    /// The address of a value in the program's data, with the length where
    /// the value is a slice or text.
    Static(RTy),
    Array(RTy, u64),
    Slice(RTy),
    Str,
    Tuple(Vec<RTy>),
    /// A struct or enum declared in the program, at its type arguments.
    Named {
        name: Name,
        args: Vec<RTy>,
        /// The implementations that its declaration's bounds were met by,
        /// where its layout asks for them ([`Cx::names_bound_types`]).
        impls: Vec<RImpl>,
    },
    FnPtr(Vec<(crate::Mode, RTy)>, RTy),
    /// The address of a function that foreign code calls.
    ExternFn(Vec<(crate::Mode, RTy)>, RTy),
    /// `!`: no value exists, so any representation serves; it is `()`.
    Never,
    /// A const argument, which only a struct or an enum holds.
    Const(u64),
    /// A logical type: nothing at run time.
    Erased,
    /// The member table of a trait: a function pointer per runtime member,
    /// of the shared ABI (`body::thunk_abi`).
    Table(Name),
    /// A type record, a type argument's witness in the shared ABI: its size,
    /// its alignment, its drop `fn(*u8 record, *u8 value)`, whether it is
    /// one pointer (`Operand::IsPointer`) and the records of `n` type
    /// arguments (issues/witness-table-dictionaries.md, R1).
    Record(usize),
    /// Concrete payload and the ordered member tables per hidden type.
    Package(RTy, Vec<Vec<Name>>),
    /// What foreign code gets for a result of an enum such as `Option`
    /// (`foreign.result`): a tag of one byte, then the payloads.
    CResult(RTy),
    /// The union of the payloads that such a result has.
    CPayload(RTy),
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

    pub(crate) fn r#static(target: RTy) -> RTy {
        RTyKind::Static(target).into()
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
            RTyKind::Named { name, args, impls } => {
                each(name);
                args.iter().for_each(|t| t.names(each));
                impls.iter().for_each(|i| i.names(each));
            }
            RTyKind::Table(name) => each(name),
            RTyKind::Package(t, groups) => {
                t.names(each);
                groups.iter().flatten().for_each(|name| each(name));
            }
            RTyKind::Tuple(ts) => ts.iter().for_each(|t| t.names(each)),
            RTyKind::Ptr(t)
            | RTyKind::Static(t)
            | RTyKind::Array(t, _)
            | RTyKind::Slice(t)
            | RTyKind::CResult(t)
            | RTyKind::CPayload(t) => t.names(each),
            RTyKind::FnPtr(ps, r) | RTyKind::ExternFn(ps, r) => {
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
            | RTyKind::Const(_)
            | RTyKind::Erased
            | RTyKind::Record(_) => {}
        }
    }
}

/// An implementation that tells apart the instances of one definition at
/// closed types. The runtime types do, unless another core type may have one of
/// them: an implementation chosen for that type may still run. What a body does
/// depends on such a type only through evidence: its own, and that which a
/// type it names carries (`core.check.evidence`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize)]
pub struct Chosen {
    implementation: Name,
    types: Vec<RTy>,
    /// Those that tell apart the implementation's own types.
    chosen: Vec<Chosen>,
}

/// A closed core type, as far as compiled code can tell it from others.
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize)]
pub struct ClosedType {
    pub(super) ty: RTy,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    chosen: Vec<Chosen>,
}

#[cfg(test)]
impl From<RTy> for ClosedType {
    /// Of a type that no other has the runtime type of.
    fn from(ty: RTy) -> Self {
        ClosedType { ty, chosen: vec![] }
    }
}

impl ClosedType {
    pub(super) fn parts(&self) -> (&[RTy], &[Chosen]) {
        (std::slice::from_ref(&self.ty), &self.chosen)
    }

    /// The names of the declarations in it, and of the implementations that
    /// tell it apart.
    pub(super) fn names(&self, each: Visit<'_>) {
        self.ty.names(each);
        self.chosen.iter().for_each(|c| c.names(each));
    }
}

impl Chosen {
    fn names(&self, each: Visit<'_>) {
        each(&self.implementation);
        self.types.iter().for_each(|t| t.names(each));
        self.chosen.iter().for_each(|c| c.names(each));
    }
}

impl fmt::Display for ClosedType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (types, chosen) = self.parts();
        arguments(f, types, chosen)
    }
}

impl fmt::Display for Chosen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.implementation)?;
        if self.types.is_empty() {
            return Ok(());
        }
        f.write_str("<")?;
        arguments(f, &self.types, &self.chosen)?;
        f.write_str(">")
    }
}

/// What a name shows between `<` and `>`.
pub(super) fn arguments(
    f: &mut fmt::Formatter<'_>,
    types: &[RTy],
    chosen: &[Chosen],
) -> fmt::Result {
    let mut before = "";
    for t in types {
        write!(f, "{before}{t}")?;
        before = ", ";
    }
    before = "; ";
    for c in chosen {
        write!(f, "{before}{c}")?;
        before = ", ";
    }
    Ok(())
}

/// The number a const argument is in an instance.
pub(super) fn number(n: &Len) -> Result<u64> {
    match n {
        Len::Lit { n } => Ok(*n),
        Len::Param { .. } => Err(unsupported("an unsubstituted const parameter")),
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
            RTyKind::Static(t) => write!(f, "Static<{t}>"),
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
            RTyKind::Named { name, args, impls } => {
                f.write_str(name)?;
                if !args.is_empty() || !impls.is_empty() {
                    f.write_str("<")?;
                    list(f, args)?;
                    for (i, r) in impls.iter().enumerate() {
                        write!(f, "{}{r}", if i == 0 { "; " } else { ", " })?;
                    }
                    f.write_str(">")?;
                }
                Ok(())
            }
            RTyKind::FnPtr(ps, r) | RTyKind::ExternFn(ps, r) => {
                f.write_str(match &**self {
                    RTyKind::ExternFn(..) => "extern fn(",
                    _ => "fn(",
                })?;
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
            RTyKind::Const(n) => write!(f, "{n}"),
            RTyKind::Erased => f.write_str("_"),
            RTyKind::Table(t) => write!(f, "table {t}"),
            RTyKind::Record(n) => write!(f, "record {n}"),
            RTyKind::CResult(t) => write!(f, "result {t}"),
            RTyKind::CPayload(t) => write!(f, "payload {t}"),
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
pub(crate) type Subst = Vec<(Name, Ty)>;

pub(crate) fn bind(params: &[TyParam], args: &[Ty]) -> Result<Subst> {
    if params.len() != args.len() {
        return Err(unsupported("a type argument list of the wrong length"));
    }
    Ok(params
        .iter()
        .map(|p| p.name)
        .zip(args.iter().cloned())
        .collect())
}

/// The evidence for the bounds of each type parameter of the item being
/// lowered, at the type [`Subst`] gives it (`core.check.evidence`).
pub(crate) type EvSubst = Vec<(c::Name, Vec<c::Ev>)>;

impl<'p> Cx<'p> {
    /// Whether a type has no part that replacing type parameters or
    /// normalizing can change: a parameter, an associated type, a trait value
    /// type or a `Merged`, which is lent as a tuple.
    fn concrete(&self, t: &Ty) -> bool {
        let all = |ts: &[Ty]| ts.iter().all(|t| self.concrete(t));
        match t {
            Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Float { .. } | Ty::Str | Ty::Never => true,
            Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => {
                self.concrete(t)
            }
            Ty::Array { elem, len } => len.param().is_none() && self.concrete(elem),
            Ty::Tuple { elems, .. } => all(elems),
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => {
                all(args)
                    && evidence.0.iter().all(|e| self.concrete_evidence(e))
                    && !declared(&self.p.structs, name).is_some_and(|d| d.merged)
            }
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                all(params) && self.concrete(ret)
            }
            Ty::Const { arg } => arg.param().is_none(),
            Ty::Assoc { .. } | Ty::Param { .. } | Ty::Logical { .. } | Ty::Any { .. } => false,
        }
    }

    fn concrete_evidence(&self, e: &c::Ev) -> bool {
        match e {
            c::Ev::Impl { types, reqs, .. } => {
                types.iter().all(|t| self.concrete(t))
                    && reqs.iter().all(|e| self.concrete_evidence(e))
            }
            c::Ev::Bound { .. } => false,
        }
    }

    /// `t` with the type parameters of `s` replaced and every associated type
    /// of a concrete receiver normalized; still a core type.
    pub(crate) fn close(&self, t: &Ty, s: &Subst) -> Ty {
        self.close_in(t, s, &[])
    }

    /// [`Cx::close`] under the type parameters `scope`, whose bounds may
    /// fix their associated types.
    pub(crate) fn close_in(&self, t: &Ty, s: &Subst, scope: &[c::TyParam]) -> Ty {
        if self.concrete(t) {
            debug_assert!(c::exactly(|| *t == self.norm(&t.subst_types(s), scope, &[])));
            return t.clone();
        }
        self.norm(&t.subst_types(s), scope, &[])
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
        // A bare parameter has no evidence to annotate or substitute.
        // Normalize its replacement in the caller's scope, as below.
        if let Ty::Param { name } = t {
            let replaced = c::kernel::lookup(s, name.as_str()).unwrap_or(t);
            debug_assert!(c::exactly(
                || *replaced == self.subst_ty_ev(t, s, evs, params)
            ));
            return self.norm(replaced, scope, &[]);
        }
        if self.concrete(t) {
            debug_assert!(c::exactly(|| {
                *t == self.norm(&self.subst_ty_ev(t, s, evs, params), scope, &[])
            }));
            return t.clone();
        }
        self.norm(&self.subst_ty_ev(t, s, evs, params), scope, &[])
    }

    /// Whether two parts of a place of type `t`, closed as [`Cx::close_ev`]
    /// does, may be one place: it has a `Merged` in it (`core.check.merged`).
    pub(crate) fn may_overlap(
        &self,
        t: &Ty,
        s: &Subst,
        evs: &EvSubst,
        params: &[c::TyParam],
    ) -> bool {
        let merged = Cell::new(false);
        self.norm_seeing(&self.subst_ty_ev(t, s, evs, params), &[], &[], &merged);
        merged.get()
    }

    /// [`Cx::close_ev`] before it normalizes
    /// (`Kernel.Program.substTyEv`).
    fn subst_ty_ev(&self, t: &Ty, s: &Subst, evs: &EvSubst, params: &[c::TyParam]) -> Ty {
        self.impls()
            .annotate_ev(
                &mut TypesOnly,
                &mut |_, u| self.norm(u, params, &[]),
                params,
                evs,
                t,
            )
            .map_ev(&mut (), &mut |_, e| {
                self.subst_ev(s, evs, params, e)
                    .unwrap_or_else(|| e.clone())
            })
            .subst_types(s)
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
                name: *name,
                types: types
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
                            r#trait: m.r#trait.clone().into(),
                            args: m.args.iter().map(|u| u.subst_types(&si)).collect(),
                            indices: List::new(),
                            bindings: List::new(),
                        };
                        let mut at =
                            |_: &mut _, c: &c::Bound| c.r#trait == *j && c.args[..] == js[..];
                        let (_, path) = impls.path_to(&mut TypesOnly, t, &[b], &mut at)?;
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

    /// The implementation the evidence names, the types its parameters
    /// take, and the evidence for their bounds.
    pub(super) fn named_impl(&self, e: &c::Ev) -> Option<(Cow<'p, c::Impl>, Subst, EvSubst)> {
        let c::Ev::Impl {
            name, types, reqs, ..
        } = e
        else {
            return None;
        };
        let m = self.impl_named(name)?;
        let s = m
            .type_params
            .iter()
            .map(|q| q.name)
            .zip(types.iter().cloned())
            .collect();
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
        let me = Ty::Param { name: p.name };
        let at = |_: &mut _, c: &c::Bound| {
            c.r#trait == b.r#trait && super::own_bound(self, c, &[]).args == b.args
        };
        let (k, via) = self
            .impls()
            .path_to(&mut TypesOnly, &me, &p.bounds, &mut { at })?;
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
        self.norm_seeing(t, scope, seen, &Cell::new(false))
    }

    /// [`Cx::norm`], which also sets `merged` where it meets a `Merged`: its
    /// result has a tuple there.
    fn norm_seeing(&self, t: &Ty, scope: &[c::TyParam], seen: &[Ty], merged: &Cell<bool>) -> Ty {
        let all = |ts: &[Ty]| {
            ts.iter()
                .map(|t| self.norm_seeing(t, scope, seen, merged))
                .collect::<Vec<_>>()
        };
        match t {
            Ty::Ptr { target } => Ty::Ptr {
                target: Box::new(self.norm_seeing(target, scope, seen, merged)),
            },
            Ty::Static { target } => Ty::Static {
                target: Box::new(self.norm(target, scope, seen)),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: Box::new(self.norm_seeing(elem, scope, seen, merged)),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: Box::new(self.norm_seeing(elem, scope, seen, merged)),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(elems).into(),
                proofs: proofs.clone(),
            },
            // both sides of a `Merged` are lent as a tuple's components are
            // (`core.check.merged`)
            Ty::Named { name, args, .. }
                if declared(&self.p.structs, name).is_some_and(|d| d.merged) =>
            {
                merged.set(true);
                Ty::Tuple {
                    elems: all(args).into(),
                    proofs: Default::default(),
                }
            }
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: *name,
                args: all(args).into(),
                indices: indices.clone(),
                evidence: evidence.clone(),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(params).into(),
                ret: Box::new(self.norm_seeing(ret, scope, seen, merged)),
            },
            Ty::ExternFn { modes, params, ret } => Ty::ExternFn {
                modes: modes.clone(),
                params: all(params).into(),
                ret: Box::new(self.norm_seeing(ret, scope, seen, merged)),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => {
                let ts = all(args);
                // A projection resolved by implementation evidence never
                // needs a copy of the normalized arguments.
                let kept = || Ty::Assoc {
                    r#trait: *r#trait,
                    name: *name,
                    args: ts.as_slice().into(),
                    indices: indices.clone(),
                    evidence: evidence.clone(),
                };
                match ts.split_first() {
                    None => kept(),
                    Some((recv @ Ty::Param { name: a }, rest)) => {
                        let kept = kept();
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
                            Some(u) => self.norm_seeing(&u, scope, &seen, merged),
                            None => kept,
                        }
                    }
                    // by the implementation its evidence names
                    Some(_) if matches!(evidence.0.first(), Some(c::Ev::Impl { .. })) => {
                        match self.ev_assoc(&evidence.0[0], name) {
                            Some(u) => self.norm_seeing(&u, scope, seen, merged),
                            None => kept(),
                        }
                    }
                    // a bound's, or one without evidence, stays as it is:
                    // no implementation is looked for
                    Some(_) => kept(),
                }
            }
            _ => t.clone(),
        }
    }

    /// Whether `t`, a normalized type, is plain: it has no cleanup and holds no
    /// permission (`Kernel.isPlain`). A field can name an associated type,
    /// so the types inside are normalized as Core does.
    pub(crate) fn plain(&self, t: &Ty) -> bool {
        c::kernel::Classes {
            structs: &self.p.structs,
            enums: &self.p.enums,
            traits: &self.p.traits,
            scope: &[],
            norm: &|t| self.norm(t, &[], &[]),
            part: &|params, types, es, t| {
                let evs = c::kernel::evidence_for(params, es);
                self.close_ev(t, &types.to_vec(), &evs, params, &[])
            },
        }
        .plain(t)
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
            // A hidden pointee is sized. Only its address travels in
            // the payload. Its type record travels with the witness.
            Ty::Ptr { target } if matches!(**target, Ty::Param { .. }) => {
                return Ok(super::body::byte_ptr());
            }
            // A pointer has a run-time part also where its target has none
            // (`mach.value`: such a value has no bytes); it points at `()`.
            Ty::Ptr { target } => {
                let target = self.rty(target)?;
                RTyKind::Ptr(if target.is_runtime() {
                    target
                } else {
                    RTy::unit()
                })
            }
            Ty::Static { target } => RTyKind::Static(self.rty(target)?),
            Ty::Array { elem, len } => RTyKind::Array(self.rty(elem)?, number(len)?),
            Ty::Const { arg } => RTyKind::Const(number(arg)?),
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
                // Core has proved that none of the open arguments is
                // stored inline. Keep the nominal shape of nested wrappers
                // while choosing a common pointee for all witnesses.
                let open = |u: &Ty| matches!(u, Ty::Param { .. });
                let args = if args.iter().any(open)
                    && self
                        .inline
                        .get_or_init(|| c::any::InlineParameters::new(self.p))
                        .fixed(t)
                {
                    // Use one placeholder at every depth. An inner tag
                    // built independently must agree with its field type
                    // after substitution into the enclosing declaration.
                    args.iter()
                        .map(|a| {
                            if open(a) {
                                Ok(RTy::int(8, false))
                            } else {
                                self.rty(a)
                            }
                        })
                        .collect::<Result<Vec<_>>>()?
                } else {
                    all(args)?
                };
                let impls = if self.names_bound_types(name) {
                    let Ty::Named { evidence, .. } = t else {
                        unreachable!("a named type")
                    };
                    // all of them or none: they are given to the bounds in order
                    self.record_impls(&evidence.0)?.unwrap_or_default()
                } else {
                    vec![]
                };
                let r = RTyKind::Named {
                    name: name.as_str().into(),
                    args,
                    impls,
                };
                if let Some(n) = self.align_number(t)
                    && proverb_target::alignment(n).is_none()
                {
                    return Err(misaligned(&r.into(), n));
                }
                r
            }
            Ty::FnPtr { modes, params, ret } | Ty::ExternFn { modes, params, ret } => {
                let mut params: Vec<(crate::Mode, RTy)> = modes
                    .iter()
                    .map(|m| super::link::mode(*m))
                    .zip(all(params)?)
                    .collect();
                // C passes nothing for a right (`foreign.callback.pointer`)
                if matches!(t, Ty::ExternFn { .. }) {
                    params.retain(|(_, t)| t.is_runtime());
                }
                let ret = self.rty(ret)?;
                match t {
                    Ty::ExternFn { .. } => RTyKind::ExternFn(params, ret),
                    _ => RTyKind::FnPtr(params, ret),
                }
            }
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

    /// Whether the layout of the struct or enum `name` asks which
    /// implementations met its bounds: a field or a payload as declared has a
    /// projection, or passes one of the bounds on.
    fn names_bound_types(&self, name: &str) -> bool {
        let asks = |t: &Ty| {
            any_component(t, &|u| match u {
                Ty::Assoc { .. } => true,
                Ty::Named { evidence, .. } => {
                    evidence.0.iter().any(|e| matches!(e, c::Ev::Bound { .. }))
                }
                _ => false,
            })
        };
        if let Some(d) = declared(&self.p.structs, name) {
            d.stored().any(|(_, t)| asks(t))
        } else if let Some(d) = declared(&self.p.enums, name) {
            d.variants.iter().any(|(_, ts)| ts.iter().any(asks))
        } else {
            false
        }
    }

    /// The implementations that `es` names, at their types, or `None` where
    /// one is not named. A hidden type has one placeholder there, as in `rty`.
    fn record_impls(&self, es: &[c::Ev]) -> Result<Option<Vec<RImpl>>> {
        let mut impls = vec![];
        for e in es {
            let c::Ev::Impl {
                name, types, reqs, ..
            } = e
            else {
                return Ok(None);
            };
            let types = types
                .iter()
                .map(|t| match t {
                    Ty::Param { .. } => Ok(RTy::int(8, false)),
                    _ => self.rty(t),
                })
                .collect::<Result<_>>()?;
            let Some(reqs) = self.record_impls(reqs)? else {
                return Ok(None);
            };
            impls.push(RImpl {
                name: name.as_str().into(),
                types,
                reqs,
            });
        }
        Ok(Some(impls))
    }

    /// Whether another core type may have the runtime type of `t`: some part
    /// of `t` has no value at run time, or is a trait value, whose runtime
    /// type leaves out what its bounds say. The runtime type alone doesn't
    /// show it, since a pointer to such a part is a pointer to `()`.
    fn shares_runtime_type(&self, t: &Ty) -> bool {
        any_component(t, &|u| match u {
            Ty::Logical { .. } | Ty::Any { .. } => true,
            Ty::Named { name, .. } => {
                declared(&self.p.structs, name).is_some_and(|d| d.phantom)
                    || declared(&self.p.enums, name).is_some_and(|d| d.phantom)
            }
            _ => false,
        })
    }

    /// What tells apart the instances of one definition at the closed types
    /// `ts`, with the evidence `es` for its bounds there.
    pub(super) fn instance_at(&self, ts: &[Ty], es: &[c::Ev]) -> Result<(Vec<RTy>, Vec<Chosen>)> {
        let types = ts.iter().map(|t| self.rty(t)).collect::<Result<Vec<_>>>()?;
        let mut chosen = vec![];
        self.chosen_at(ts, es, &mut chosen)?;
        Ok((types, chosen))
    }

    /// The implementations that tell apart what is at `ts`, with the evidence
    /// `es`. Inside a trait value, `ts` may name the types that it hides.
    fn chosen_at(&self, ts: &[Ty], es: &[c::Ev], chosen: &mut Vec<Chosen>) -> Result<()> {
        if !ts.iter().any(|t| self.shares_runtime_type(t)) {
            return Ok(());
        }
        for t in ts.iter().filter(|t| self.shares_runtime_type(t)) {
            self.chosen_in(t, chosen)?;
        }
        self.chosen_by(es, chosen)
    }

    /// The implementations that `es` names, at their types. A hidden type has
    /// one placeholder there, as in `rty`: what runs for it comes with the
    /// trait value.
    fn chosen_by(&self, es: &[c::Ev], chosen: &mut Vec<Chosen>) -> Result<()> {
        let at = |t: &Ty| match t {
            Ty::Param { .. } => Ok(RTy::int(8, false)),
            _ => self.rty(t),
        };
        for e in es {
            if let c::Ev::Impl {
                name, types, reqs, ..
            } = e
            {
                let mut inner = vec![];
                self.chosen_at(types, reqs, &mut inner)?;
                chosen.push(Chosen {
                    implementation: name.as_str().into(),
                    types: types.iter().map(at).collect::<Result<_>>()?,
                    chosen: inner,
                });
            }
        }
        Ok(())
    }

    /// The implementations in the evidence that the type `t` carries.
    fn chosen_in(&self, t: &Ty, out: &mut Vec<Chosen>) -> Result<()> {
        let mut at = |ts: &[Ty], es: &[c::Ev]| self.chosen_at(ts, es, out);
        match t {
            Ty::Ptr { target } if matches!(**target, Ty::Param { .. }) => Ok(()),
            Ty::Ptr { target: u }
            | Ty::Static { target: u }
            | Ty::Array { elem: u, .. }
            | Ty::Slice { elem: u }
            | Ty::Any { body: u, .. } => at(std::slice::from_ref(u), &[]),
            Ty::Tuple { elems, .. } => at(elems, &[]),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                at(params, &[])?;
                at(std::slice::from_ref(ret), &[])
            }
            // The enclosing runtime type has already been checked. An
            // erased tag is supplied by the package, not by this instance.
            // Still identify concrete evidence carried alongside the tag.
            Ty::Named { args, evidence, .. }
                if args.iter().any(|u| matches!(u, Ty::Param { .. })) =>
            {
                for u in args {
                    self.chosen_in(u, out)?;
                }
                self.chosen_by(&evidence.0, out)
            }
            Ty::Named { args, evidence, .. } => at(args, &evidence.0),
            _ => Ok(()),
        }
    }

    /// The closed type `t`, with the evidence `es` for a trait it is used at.
    pub(super) fn closed_type(&self, t: &Ty, es: &[c::Ev]) -> Result<ClosedType> {
        let (mut types, chosen) = self.instance_at(std::slice::from_ref(t), es)?;
        let ty = types.pop().expect("one type gives one runtime type");
        Ok(ClosedType { ty, chosen })
    }

    /// Whether a type is made of a struct declared with a number that is no
    /// alignment, or points to one (`Erase.misaligned`).
    pub(crate) fn is_misaligned(&self, t: &Ty) -> bool {
        self.finds_misaligned(t, &mut vec![])
    }

    /// [`Cx::is_misaligned`], but for the types in `seen`.
    fn finds_misaligned(&self, t: &Ty, seen: &mut Vec<Ty>) -> bool {
        let may = |u: &Ty| {
            matches!(u, Ty::Assoc { .. })
                || matches!(u, Ty::Named { name, .. }
                    if self.may_misalign().contains(name))
        };
        if !any_component(t, &may) {
            return false;
        }
        let t = self.close(t, &vec![]);
        let mut any = |ts: &[Ty]| ts.iter().any(|u| self.finds_misaligned(u, seen));
        match &t {
            Ty::Ptr { target: u }
            | Ty::Static { target: u }
            | Ty::Array { elem: u, .. }
            | Ty::Slice { elem: u } => any(std::slice::from_ref(u)),
            Ty::Any { body, .. } => any(std::slice::from_ref(body)),
            Ty::Tuple { elems, .. } => any(elems),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                any(std::slice::from_ref(ret)) || any(params)
            }
            Ty::Named { args, .. } => {
                if seen.contains(&t) || too_large(args) {
                    return false;
                }
                seen.push(t.clone());
                let mut any = |ts: &[Ty]| ts.iter().any(|u| self.finds_misaligned(u, seen));
                self.align_number(&t)
                    .is_some_and(|n| proverb_target::alignment(n).is_none())
                    || any(args)
                    || (self.struct_fields(&t).unwrap_or_default())
                        .iter()
                        .any(|(_, u)| any(std::slice::from_ref(u)))
                    || (self.enum_variants(&t).unwrap_or_default())
                        .iter()
                        .any(|(_, us)| any(us))
            }
            _ => false,
        }
    }

    /// The structs and enums that [`Cx::is_misaligned`] may hold for at some
    /// arguments, whatever those are: a struct aligned to a parameter or to
    /// no alignment, and all that name one. Most functions name none, so
    /// their types are not expanded.
    fn may_misalign(&self) -> &FxSet<Name> {
        self.may_misalign.get_or_init(|| {
            let mut found: FxSet<Name> = (self.p.structs.iter())
                .filter(|d| match d.align {
                    Some(Len::Lit { n }) => proverb_target::alignment(n).is_none(),
                    Some(Len::Param { .. }) => true,
                    None => false,
                })
                .map(|d| Name::from(&d.name))
                .collect();
            let mut before = 0;
            while before != found.len() {
                before = found.len();
                let names = |t: &Ty| {
                    any_component(t, &|u| match u {
                        Ty::Named { name, .. } => found.contains(name),
                        Ty::Assoc { .. } => true,
                        _ => false,
                    })
                };
                let structs = (self.p.structs.iter())
                    .filter(|d| d.parts().any(names))
                    .map(|d| Name::from(&d.name));
                let enums = (self.p.enums.iter())
                    .filter(|d| d.variants.iter().any(|(_, ts)| ts.iter().any(names)))
                    .map(|d| Name::from(&d.name));
                let more: Vec<_> = structs.chain(enums).collect();
                found.extend(more);
            }
            found
        })
    }

    /// The type parameters of the struct or enum named `name`.
    pub(crate) fn type_params_of(&self, name: &str) -> &'p [c::TyParam] {
        let s = declared(&self.p.structs, name).map(|d| &d.type_params);
        let e = || declared(&self.p.enums, name).map(|d| &d.type_params);
        s.or_else(e).map_or(&[], |ps| ps)
    }

    /// The function of the `Drop` implementation of `t`'s struct or enum, but
    /// for a derived one, which only ends the parts in order.
    pub(crate) fn drop_fn(&self, t: &Ty) -> Option<&'p str> {
        let Ty::Named { name, .. } = t else {
            return None;
        };
        let (s, e) = (
            declared(&self.p.structs, name),
            declared(&self.p.enums, name),
        );
        let drop = s.map(|d| (&d.drop, d.derived_drop));
        let (drop, derived) = drop.or_else(|| e.map(|d| (&d.drop, d.derived_drop)))?;
        drop.as_deref().filter(|_| !derived)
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
        let close = |t: &Ty| self.close_ev(t, &s, &evs, &d.type_params, &[]);
        let fields: Vec<Ty> = d.parts().map(close).collect();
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

    /// The fields of a struct whose numbers its proofs bound, with the spare
    /// values that this leaves (`core.check.spare`).
    pub(crate) fn bounded_numbers(
        &self,
        t: &Ty,
    ) -> Result<Vec<(String, Option<proverb_target::layout::Spare>)>> {
        use c::conditions::{Read, read};
        let Ty::Named { name, args, .. } = t else {
            return Ok(vec![]);
        };
        let Some(d) = declared(&self.p.structs, name).filter(|d| !d.conditions.is_empty()) else {
            return Ok(vec![]);
        };
        let types: Vec<_> = (d.type_params.iter().map(|p| p.name.as_str().into()))
            .zip(args.iter().cloned())
            .collect();
        let mut out = vec![];
        for (f, t) in self.struct_fields(t)? {
            match read(d, &types, &f, &t, self.target.pointer_width.bits()) {
                Read::Nothing => {}
                Read::Spare(s) => out.push((f, s)),
                Read::Open => return Err(unsupported("an unsubstituted const parameter")),
            }
        }
        Ok(out)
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
        d.stored()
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
                    return Ok((f.to_string(), (**target).clone()));
                }
                Ok((f.to_string(), ty))
            })
            .collect()
    }

    /// Whether a value of type `t` has a cell in it (`cell.holds`), not
    /// behind a pointer. A static's place counts as one.
    pub(crate) fn holds_cell(&self, t: &Ty) -> bool {
        let any = |ts: &[Ty]| ts.iter().any(|t| self.holds_cell(t));
        match t {
            Ty::Tuple { elems, .. } => any(elems),
            Ty::Array { elem, .. } => self.holds_cell(elem),
            Ty::Named { name, .. } if declared(&self.p.structs, name).is_some() => {
                declared(&self.p.structs, name).is_some_and(|d| d.cell.is_some())
                    || self.static_mut_of(t).is_some()
                    || (self.struct_fields(t))
                        .is_ok_and(|fs| fs.iter().any(|(_, t)| self.holds_cell(t)))
            }
            Ty::Named { .. } => {
                (self.enum_variants(t)).is_ok_and(|vs| vs.iter().any(|(_, ts)| any(ts)))
            }
            _ => false,
        }
    }

    /// `T`, if `t` is a `StaticMut<T>` (`static.mut.handle`), by its shape:
    /// a key, a `Slot<T>` and a `Slot<bool>` (`Kernel::static_mut_of`).
    pub(crate) fn static_mut_of(&self, t: &Ty) -> Option<Ty> {
        let nat = |key: &Ty| {
            matches!(key, Ty::Logical { ty: LogicalTy::Ty { r#type }, .. }
                if matches!(self.st.tm_view(*r#type), View::Const { name, .. }
                    if self.st.name(name) == "Nat"))
        };
        match self.struct_fields(t).ok()?.as_slice() {
            [(_, key), (_, storage), (_, mark)] if nat(key) => {
                (self.slot_of(mark)? == Ty::Bool).then(|| self.slot_of(storage))?
            }
            _ => None,
        }
    }

    /// `T`, if `t` is a union that holds nothing or a `T` (`Kernel.slotOf`).
    fn slot_of(&self, t: &Ty) -> Option<Ty> {
        let Ty::Named { name, .. } = t else {
            return None;
        };
        if !declared(&self.p.enums, name)?.union {
            return None;
        }
        match self.enum_variants(t).ok()?.as_slice() {
            [(_, empty), (_, full)] if empty.is_empty() => match full.as_slice() {
                [held] => Some(held.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether a part with a type of these has no values, as the layout of a
    /// type around it asks (`layout.enum.absent`, `layout_term` of the core).
    pub(crate) fn any_never(&self, ts: &[Ty]) -> Result<bool> {
        for t in ts {
            if self.never(t)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a type has no values: it is `!`, or has a part that has none.
    pub(crate) fn never(&self, t: &Ty) -> Result<bool> {
        Ok(match t {
            Ty::Never => true,
            Ty::Tuple { elems, .. } => self.any_never(elems)?,
            Ty::Array { elem, len } => !matches!(len, Len::Lit { n: 0 }) && self.never(elem)?,
            Ty::Named { name, .. } => {
                if declared(&self.p.structs, name).is_some() {
                    let fields = self.struct_fields(t)?;
                    fields
                        .iter()
                        .try_fold(false, |n, f| Ok(n || self.never(&f.1)?))?
                } else if declared(&self.p.enums, name)
                    .is_some_and(|d| !d.phantom && !d.union && d.tag.is_none())
                {
                    let variants = self.enum_variants(t)?;
                    variants
                        .iter()
                        .try_fold(true, |n, v| Ok(n && self.any_never(&v.1)?))?
                } else {
                    false
                }
            }
            _ => false,
        })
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
