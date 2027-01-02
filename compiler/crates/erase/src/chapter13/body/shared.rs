//! Shared bodies of generic functions, their adapters and the thunks of
//! member tables (issues/witness-table-dictionaries.md, build notes 3-5).
//!
//! A type is *dynamic* when it mentions a type parameter of the shared body.
//! The shared ABI of a generic function takes, before its own parameters, a
//! size and an alignment (`u64`) per type parameter and a member-table
//! pointer per bound, in declaration order, then a pointer to the words of each
//! enum in its signature whose layout depends on a type parameter
//! ([`super::enum_layout`]); a parameter of dynamic type, by
//! value or by reference, comes as a byte pointer, and a dynamic result goes
//! through a byte pointer passed last, the function returning `()`.
//!
//! In the body, each dynamic local is a slot of the slot stack made on
//! entry, and each place of dynamic type is a local holding its address.
//! The sizes, alignments and offsets of the dynamic types the body names
//! are computed on entry, by the backends' layout rule as IR arithmetic
//! (`proverb_codegen::native_layout`, `CoreSpec.Layout`). A move or copy of
//! a dynamic value copies its bytes; a field of concrete type under a
//! dynamic place is read through a typed pointer at its offset.

use super::super::data;
use super::super::ty::number;
use super::super::{
    ENUM_LAYOUT, RECORD_DROP_NONE, Table, bound_at, bound_refs, bound_tables, own_bound,
    runtime_members, trait_decl,
};
use super::*;
use proverb_core::chapter13::{List, layout};
use std::collections::HashSet;
use std::rc::Rc;

mod constraints;
pub(crate) use constraints::Constraints;

fn drop_bound<'p>(cx: &Cx<'p>, family: &str) -> Option<&'p c::TraitDecl> {
    declared(&cx.p.traits, family).filter(|d| d.members.iter().any(|m| m.1.drop_def))
}

/// Choose the shared ABI in the callee's declaration scope. Both
/// callers and definitions must see the same fixed projections before
/// deciding which arguments and results travel by address.
pub(super) fn shared_sig(
    cx: &Cx<'_>,
    sig: Option<std::borrow::Cow<'_, c::FnSig>>,
) -> Result<SharedSig> {
    let sig =
        sig.ok_or_else(|| unsupported("a call of a function the program does not declare"))?;
    // Ordinary calls with Drop bounds specialize (see requirements below).
    // A shared call on an opened witness can instead carry the built-in
    // Discard evidence. Its three permission lists are all empty and its
    // destructor already lives in the type record. Check the evidence at
    // the call before using this ABI.
    let mut type_params = sig.type_params.clone();
    for p in &mut type_params {
        for b in &mut p.bounds {
            if let Some(d) = drop_bound(cx, &b.r#trait) {
                b.bindings = d.assocs.iter().map(|a| (*a, Ty::unit())).collect();
            }
        }
    }
    let closed = close_sig_in(cx, &sig, &Subst::new(), &type_params);
    let mut layouts = vec![];
    for (_, (_, t)) in &closed.params {
        passed_layouts(cx, t, &mut layouts);
    }
    match &closed.ret {
        FnResult::Owned { ty } => passed_layouts(cx, ty, &mut layouts),
        FnResult::Places { components } => {
            for (_, t) in components {
                passed_layouts(cx, t, &mut layouts);
            }
        }
    }
    Ok(SharedSig {
        type_params,
        layouts,
        params: closed.params,
        ret: closed.ret,
        intrinsic: closed.intrinsic,
    })
}

/// Whether the layout of this type is that of an enum without a declared tag.
fn lays_out(cx: &Cx<'_>, t: &Ty) -> bool {
    matches!(t, Ty::Named { name, .. }
        if declared(&cx.p.enums, name).is_some_and(|d| !d.union && d.tag.is_none()))
}

/// Whether the order of the fields of `t`, a tuple or a struct, depends on a type
/// parameter.
fn orders(cx: &Cx<'_>, t: &Ty) -> Result<bool> {
    let fields = match t {
        Ty::Tuple { elems, .. } => elems.to_vec(),
        Ty::Named { name, .. }
            if declared(&cx.p.structs, name).is_some_and(|d| !d.fixed_layout && !d.phantom) =>
        {
            cx.struct_fields(t)?.into_iter().map(|f| f.1).collect()
        }
        _ => return Ok(false),
    };
    let mut some = 0;
    for t in &fields {
        some += usize::from(mentions_param(t) || cx.rty(t)?.is_runtime());
    }
    Ok(some > 1 && form(cx, t, &mentions_param)?.is_none())
}

/// The types in `t` whose layout a shared body gets: `t` itself, and those in a
/// tuple, in an array and among the arguments of such a type. Any other is laid
/// out when the body starts.
fn passed_layouts(cx: &Cx<'_>, t: &Ty, out: &mut Vec<Ty>) {
    if !mentions_param(t) {
        return;
    }
    let passed = lays_out(cx, t) || orders(cx, t).unwrap_or(false);
    if passed && !out.contains(t) {
        out.push(t.clone());
    }
    match t {
        Ty::Tuple { elems, .. } => elems.iter().for_each(|t| passed_layouts(cx, t, out)),
        Ty::Array { elem, .. } | Ty::Slice { elem } => passed_layouts(cx, elem, out),
        Ty::Named { args, .. } if passed => {
            args.iter().for_each(|t| passed_layouts(cx, t, out));
        }
        _ => {}
    }
}

/// The type of the words of a layout: those that `$layout.enum` writes for an enum,
/// and [`product_words`] for a struct or a tuple.
fn words_rty(cx: &Cx<'_>, t: &Ty) -> Result<RTy> {
    use super::enum_layout::{HEADER, PART, result};
    let fields = match t {
        Ty::Tuple { elems, .. } => elems.len(),
        _ if lays_out(cx, t) => {
            let variants = cx.enum_variants(t)?;
            let each = variants.iter().map(|(_, ts)| HEADER + PART * ts.len());
            let words = result::WORDS + each.sum::<usize>();
            return Ok(RTy::array(RTy::int(64, false), words as u64));
        }
        _ => cx.struct_fields(t)?.len(),
    };
    Ok(product_words(cx, fields))
}

/// The layout of a struct or a tuple of so many fields: its size, its alignment, its
/// spare values, and the offset of each field.
pub(crate) fn product_words(cx: &Cx<'_>, fields: usize) -> RTy {
    let mut parts = vec![cx.usize_rty(); 2];
    parts.extend(vec![RTy::int(64, false); Spare::ALL.len()]);
    parts.push(RTy::array(cx.usize_rty(), fields as u64));
    RTy::tuple(parts)
}

/// A runtime type laid out as `t` is, where that is the same for every type
/// that its parameters stand for: none of them lies in it, other than behind a
/// pointer. `open` tells the types that depend on one.
fn form(cx: &Cx<'_>, t: &Ty, open: &dyn Fn(&Ty) -> bool) -> Result<Option<RTy>> {
    if !open(t) {
        return cx.rty(t).map(Some);
    }
    let byte = RTy::int(8, false);
    Ok(match t {
        Ty::Static { target } if matches!(**target, Ty::Slice { .. }) => {
            Some(RTyKind::Static(RTy::slice(byte)).into())
        }
        Ty::Ptr { .. } | Ty::Static { .. } | Ty::FnPtr { .. } => Some(byte_ptr()),
        Ty::Array {
            elem,
            len: c::Len::Lit { n },
        } => form(cx, elem, open)?.map(|e| RTy::array(e, *n)),
        Ty::Tuple { elems, .. } => {
            let parts = elems.iter().map(|t| form(cx, t, open));
            let parts: Option<Vec<_>> = parts.collect::<Result<_>>()?;
            parts.map(RTy::tuple)
        }
        Ty::Named { name, args, .. } => {
            let (phantom, parts) = match declared(&cx.p.structs, name) {
                Some(d) => {
                    let fields = cx.struct_fields(t)?;
                    (d.phantom, fields.into_iter().map(|f| f.1).collect())
                }
                None => {
                    let variants = cx.enum_variants(t)?;
                    let parts: Vec<_> = variants.into_iter().flat_map(|v| v.1).collect();
                    let d = declared(&cx.p.enums, name);
                    (d.is_some_and(|d| d.phantom), parts)
                }
            };
            if phantom {
                return Ok(Some(RTyKind::Erased.into()));
            }
            if cx.names_bound_types(name) {
                return Ok(None);
            }
            for t in &parts {
                if form(cx, t, open)?.is_none() {
                    return Ok(None);
                }
            }
            // In Slot<Ptr<T>> the pointer itself is stored inline. Only
            // its pointee may shrink to a byte. Keep compound arguments
            // intact or fall back to a dynamic layout if still open.
            if args
                .iter()
                .any(|a| open(a) && !matches!(a, Ty::Param { .. }))
            {
                return Ok(cx.rty(t).ok());
            }
            let args = args.iter().map(|a| match open(a) {
                true => Ok(byte),
                false => cx.rty(a),
            });
            let named = RTyKind::Named {
                name: name.as_str().into(),
                args: args.collect::<Result<_>>()?,
                impls: vec![],
            };
            Some(named.into())
        }
        _ => None,
    })
}

/// What a call of the shared ABI passes.
#[derive(Default)]
struct SharedArgs {
    args: Vec<Arg>,
    /// Each lent place with the part of a tuple made for the call that it
    /// gets its value from afterwards.
    put_back: Vec<(Place, Place)>,
}

impl SharedArgs {
    fn push(&mut self, value: Operand) {
        self.args.push(Arg::Value(value));
    }
}

/// Each open snapshots the package's static addresses at that program
/// point. Nested opens can still use earlier witnesses.
pub(super) struct Opened {
    name: String,
    record: LocalId,
    layout: LocalId,
    tables: Vec<(String, LocalId)>,
}

// A checked loan establishes equality of the ordered parts. Only
// the count per element survives in a descriptor (Run.regroup). The
// extent of the slice stays the same, so elements with bytes are counted
// by their sizes, and elements without bytes by their parts.
struct Concrete<'a, 'p>(&'a Cx<'p>);

/// Cancel factors before multiplying. A zero-sized nested array can
/// have more parts than u64::MAX even when the ratio fits in a word.
fn count_change(mut source: Vec<u64>, mut target: Vec<u64>) -> Option<(Op, u64)> {
    for s in &mut source {
        for d in &mut target {
            if *s == 1 {
                break;
            }
            let (mut a, mut b) = (*s, *d);
            while b != 0 {
                (a, b) = (b, a % b);
            }
            *s /= a;
            *d /= a;
        }
    }
    let s = source.into_iter().try_fold(1u64, u64::checked_mul)?;
    let d = target.into_iter().try_fold(1u64, u64::checked_mul)?;
    match (s, d) {
        (n @ 1.., 1) => Some((Op::Mul, n)),
        (1, n @ 1..) => Some((Op::Div, n)),
        _ => None,
    }
}

#[test]
fn only_the_ratio_of_part_counts_must_fit() {
    assert!(matches!(count_change(vec![], vec![]), Some((Op::Mul, 1))));
    assert!(matches!(
        count_change(vec![6, 10], vec![4, 5]),
        Some((Op::Mul, 3))
    ));
    assert!(matches!(
        count_change(vec![4, 5], vec![6, 10]),
        Some((Op::Div, 3))
    ));
    let big = u64::MAX;
    assert!(matches!(
        count_change(vec![big, big, 2], vec![big, big]),
        Some((Op::Mul, 2))
    ));
    assert!(count_change(vec![6], vec![4]).is_none());
    assert!(count_change(vec![big, 2], vec![]).is_none());
}

impl Concrete<'_, '_> {
    /// Each base record and empty-array marker contributes one, regardless
    /// of its byte size. Descend only through an array or a payload.
    fn factors(&self, mut t: Ty) -> Result<Vec<u64>> {
        let mut factors = vec![];
        loop {
            match t {
                Ty::Array {
                    len: c::Len::Lit { n: 0 },
                    ..
                } => break,
                Ty::Array {
                    elem,
                    len: c::Len::Lit { n },
                } => {
                    factors.push(n);
                    t = *elem;
                }
                Ty::Array { .. } => {
                    return Err(unsupported("a non-concrete structural array length"));
                }
                _ => match self.union_payload(&t).or_else(|| Some(self.payload(&t)?.1)) {
                    Some(part) => t = part,
                    None => break,
                },
            }
        }
        Ok(factors)
    }

    /// How the count of a slice changes from elements `t` to elements `u`.
    fn change(&mut self, t: Ty, u: Ty) -> Result<Option<(Op, u64)>> {
        let sizes = [&t, &u].map(|t| layout::dimensions(self, t).map(|(size, _)| size));
        if let [Some(a @ 1..), Some(b @ 1..)] = sizes
            && let (Ok(a), Ok(b)) = (a.try_into(), b.try_into())
        {
            return Ok(count_change(vec![a], vec![b]));
        }
        Ok(count_change(self.factors(t)?, self.factors(u)?))
    }

    /// The one payload of a union whose other variants are empty
    /// (`Protection.unionPayload`).
    fn union_payload(&self, t: &Ty) -> Option<Ty> {
        let Ty::Named { name, .. } = t else {
            return None;
        };
        if !declared(&self.0.p.enums, name)?.union {
            return None;
        }
        let variants = self.0.enum_variants(t).ok()?;
        let mut full = variants.into_iter().filter(|(_, ts)| !ts.is_empty());
        match (full.next(), full.next()) {
            (Some((_, mut ts)), None) if ts.len() == 1 => ts.pop(),
            _ => None,
        }
    }

    fn payload(&self, t: &Ty) -> Option<(String, Ty)> {
        let Ty::Named { name, .. } = t else {
            return None;
        };
        let i = declared(&self.0.p.structs, name)?.coerce_field?;
        self.0.struct_fields(t).ok()?.into_iter().nth(i)
    }
}

impl<'p> layout::Declarations<'p> for Concrete<'_, 'p> {
    fn width(&self) -> u32 {
        self.0.target.pointer_width.bits()
    }
    fn scalar_align(&self) -> proverb_target::ScalarAlign {
        self.0.target.scalar_align
    }
    fn r#struct(&self, name: &str) -> Option<&'p c::StructDecl> {
        declared(&self.0.p.structs, name)
    }
    fn r#enum(&self, name: &str) -> Option<&'p c::EnumDecl> {
        declared(&self.0.p.enums, name)
    }
    fn normal(&mut self, t: Ty) -> Ty {
        t
    }
    fn phantom(&mut self, t: &Ty) -> bool {
        self.0.rty(t).is_ok_and(|t| !t.is_runtime())
    }
    fn part(&mut self, params: &[c::TyParam], types: &[(c::Name, Ty)], es: &[c::Ev], t: &Ty) -> Ty {
        let evs = c::kernel::evidence_for(params, es);
        self.0.close_ev(t, &types.to_vec(), &evs, params, &[])
    }
    fn open(&mut self, _: &Ty) -> Option<c::TmTree> {
        None
    }
}

pub(super) fn view_element(t: &Ty) -> Option<Ty> {
    match t {
        Ty::Slice { elem } => Some((**elem).clone()),
        Ty::Str => Some(Ty::Int {
            width: 8,
            signed: false,
            size: false,
        }),
        _ => None,
    }
}

impl Fx<'_, '_> {
    fn opened_witness(&self, name: &str) -> Option<&Opened> {
        self.opened.iter().rev().find(|w| w.name == name)
    }

    /// A shared callee can forward the same checked Discard evidence.
    fn shared_discard(&self, name: &str, family: &str) -> bool {
        self.shared.is_some()
            && self.opened_witness(name).is_none()
            && self
                .scope
                .iter()
                .any(|p| p.name == name && p.bounds.iter().any(|b| b.r#trait == family))
    }

    fn bound_table(&self, name: &str, family: &str, args: &[Ty]) -> Option<LocalId> {
        if let Some(w) = self.opened_witness(name) {
            // package_groups accepts only argument-free bounds.
            if !args.is_empty() {
                return None;
            }
            return w
                .tables
                .iter()
                .find(|(i, _)| i == family)
                .map(|(_, id)| *id);
        }
        self.shared.as_ref()?.tables.iter().find_map(|slot| {
            (slot.param == name && slot.bound.r#trait == family && slot.bound.args == args)
                .then_some(slot.local)
        })
    }

    /// Rebuild a tagged struct as the common payload. The concrete
    /// instance and its erased version have distinct nominal IR types
    /// even though every stored field has the same type. A surrounding
    /// tuple has to change its nominal IR type as well.
    fn package_body(&mut self, body: &Ty, value: Operand) -> Result<Operand> {
        if !mentions_param(body) {
            return Ok(value);
        }
        let rt = self.rty(body)?;
        let fields = match body {
            Ty::Ptr { target } if matches!(**target, Ty::Param { .. }) => {
                return Ok(self.byte_cast(value));
            }
            Ty::Array { elem, len } => {
                let Operand::Read(path) = value else {
                    return Err(unsupported("a compound payload without a place"));
                };
                let dst = self.temp(rt);
                let start = self.stmts.len();
                let block = self.array_loop(number(len)?, |fx, i| {
                    let inner = fx.stmts.len();
                    let src = Operand::Read(path.element(Index::Local(i)));
                    let part = fx.package_body(elem, src)?;
                    let mut work = vec![];
                    fx.flush(inner, &mut work);
                    let at = Place::local(dst).element(Index::Local(i));
                    work.push(fx.emit(Stmt::Assign(at, Value::Use(part))));
                    Ok(fx.emit(Stmt::Block(work)))
                })?;
                // Only the outer block goes into the enclosing statement.
                self.branch_arms.extend(start..block.0);
                return Ok(Operand::Read(Place::local(dst)));
            }
            Ty::Named { name, .. } if declared(&self.cx.p.enums, name).is_some() => {
                let Operand::Read(path) = value else {
                    return Err(unsupported("an enum payload without a place"));
                };
                let dst = self.temp(rt);
                let id = self.type_id(rt).0;
                let start = self.stmts.len();
                let mut arms = vec![];
                for (vi, (_, fields)) in self.cx.enum_variants(body)?.into_iter().enumerate() {
                    let inner = self.stmts.len();
                    let mut parts = vec![];
                    for field in fields {
                        if self.rty(&field)?.is_runtime() {
                            let part = path.clone().then(Proj::Payload {
                                variant: vi,
                                field: parts.len(),
                            });
                            parts.push(self.package_body(&field, Operand::Read(part))?);
                        }
                    }
                    self.emit(Stmt::Assign(Place::local(dst), Value::Enum(id, vi, parts)));
                    let mut work = vec![];
                    self.flush(inner, &mut work);
                    arms.push(Arm {
                        variant: vi,
                        binds: vec![],
                        body: self.emit(Stmt::Block(work)),
                    });
                }
                self.branch_arms.extend(start..self.stmts.len());
                self.emit(Stmt::CasePlace(path, arms));
                return Ok(Operand::Read(Place::local(dst)));
            }
            Ty::Named { .. } => self
                .cx
                .struct_fields(body)?
                .into_iter()
                .map(|(_, t)| t)
                .collect(),
            Ty::Tuple { elems, .. } => elems.clone(),
            _ => return Err(unsupported("a compound payload containing an opened type")),
        };
        let Operand::Read(path) = value else {
            return Err(unsupported("a compound payload without a place"));
        };
        let mut parts = vec![];
        for field in fields {
            if self.rty(&field)?.is_runtime() {
                let part = Operand::Read(path.clone().field(parts.len()));
                parts.push(self.package_body(&field, part)?);
            }
        }
        let x = self.temp(rt);
        let id = self.type_id(rt).0;
        self.emit(Stmt::Assign(Place::local(x), Value::Struct(id, parts)));
        Ok(Operand::Read(Place::local(x)))
    }

    pub(super) fn package(
        &mut self,
        t: &Ty,
        witnesses: &[Ty],
        evidence: &[c::Ev],
        o: &c::Operand,
    ) -> Result<Option<Value>> {
        if t.is_logical() {
            return Ok(None);
        }
        let rt = self.rty(t)?;
        let RTyKind::Package(payload, groups) = &*rt else {
            return Err(unsupported("a trait value"));
        };
        // a Phantom payload has no field (`erase.phantom`): the package
        // is its witnesses alone
        let mut fields = vec![];
        if payload.is_runtime() {
            let value = self
                .operand(o)?
                .ok_or_else(|| unsupported("a trait value"))?;
            let Ty::Any { body, .. } = t else {
                unreachable!()
            };
            fields.push(self.package_body(body, value)?);
        }
        // each binder's evidence, one per bound it declares (`core.any.dyn`)
        let binders = match t {
            Ty::Any { binders, .. } => self.cx.any_params(binders),
            _ => vec![],
        };
        let mut evs = evidence.iter().map(|e| self.close_evidence(e));
        let per_binder: Vec<Vec<c::Ev>> = binders
            .iter()
            .map(|p| evs.by_ref().take(p.bounds.len()).collect())
            .collect();
        for (k, (w, group)) in witnesses.iter().zip(groups).enumerate() {
            let u = self.close(w);
            fields.push(if let Ty::Param { name } = &u {
                let opened = self
                    .opened_witness(name)
                    .ok_or_else(|| unsupported("a trait value"))?;
                Operand::Read(Place::local(opened.record))
            } else {
                self.static_record(&u)
            });
            for family in group {
                let bound = c::Bound::new(&**family);
                let e = binders
                    .get(k)
                    .zip(per_binder.get(k))
                    .and_then(|(p, es)| self.cx.brought_ev(p, es, &bound));
                // A package can outlive this frame. Only forward a table
                // from the opened package, never a temporary call table.
                if let Ty::Param { name } = &u
                    && self
                        .bound_table(name, &bound.r#trait, &bound.args)
                        .is_none()
                {
                    return Err(unsupported("repacking an opened witness with a new bound"));
                }
                fields.push(self.table_of(&bound, &u, e)?);
            }
        }
        Ok(Some(Value::Struct(self.type_id(rt).0, fields)))
    }

    /// Drop a payload in the scope of its witnesses. Each dependent field
    /// uses the same records. Closed fields keep their ordinary glue.
    fn payload_drop(&mut self, t: &Ty, p: c::Place) -> Result<Value> {
        if !self.cleanup(t)? {
            return Ok(Value::Use(Operand::Unit));
        }
        if !mentions_param(t) {
            let PlaceL::Whole(q, _) = self.place(&p)? else {
                return Err(unsupported("a drop of a place that is not whole"));
            };
            return Ok(Value::Call(self.glue(t)?, vec![Arg::Mutable(q)]));
        }
        if let (Some(g), Ty::Named { args, evidence, .. }) = (self.cx.drop_fn(t), t) {
            // Use the ordinary destructor path: it checks the closed
            // permission lists and supplies empty loans only for Discard.
            let PlaceL::Whole(path, _) = self.place(&p)? else {
                return Err(unsupported("a destructor without a whole payload"));
            };
            let start = self.stmts.len();
            let call = self.own_drop(path, g, decl_params(self.cx, t), args, &evidence.0)?;
            self.branch_arms.extend(start..call.0);
            return Ok(Value::Use(Operand::Unit));
        }
        if let Ty::Array { elem, len } = t {
            let PlaceL::Whole(path, _) = self.place(&p)? else {
                return Err(unsupported("a drop of a place that is not whole"));
            };
            let start = self.stmts.len();
            let block = self.array_loop(number(len)?, |fx, i| {
                // Lend the current element to the ordinary destructor path.
                // Its address calculation belongs inside the loop.
                let inner = fx.stmts.len();
                let x = format!("$element{}", i.0);
                let at = Bind::Place(path.element(Index::Local(i)), (**elem).clone());
                let previous = fx.names.insert(x.clone(), at);
                let call = fx.payload_drop(elem, c::Place::Loc { x: x.clone() })?;
                if let Some(old) = previous {
                    fx.names.insert(x, old);
                } else {
                    fx.names.remove(&x);
                }
                let mut work = vec![];
                fx.flush(inner, &mut work);
                let u = fx.temp(RTy::unit());
                work.push(fx.emit(Stmt::Assign(Place::local(u), call)));
                Ok(fx.emit(Stmt::Block(work)))
            })?;
            self.branch_arms.extend(start..block.0);
            return Ok(Value::Use(Operand::Unit));
        }
        if let Ty::Named { name, .. } = t
            && declared(&self.cx.p.enums, name).is_some()
        {
            let PlaceL::Whole(path, _) = self.place(&p)? else {
                return Err(unsupported("a drop of an enum without a place"));
            };
            let start = self.stmts.len();
            let mut arms = vec![];
            for (vi, (variant, types)) in self.cx.enum_variants(t)?.into_iter().enumerate() {
                let inner = self.stmts.len();
                let payload = c::Place::Payload {
                    p: Box::new(p.clone()),
                    variant,
                };
                for (i, field) in types.iter().enumerate() {
                    if self.cleanup(field)? {
                        let part = c::Place::Field {
                            p: Box::new(payload.clone()),
                            f: i.to_string(),
                        };
                        let call = self.payload_drop(field, part)?;
                        let u = self.temp(RTy::unit());
                        self.emit(Stmt::Assign(Place::local(u), call));
                    }
                }
                let mut work = vec![];
                self.flush(inner, &mut work);
                arms.push(Arm {
                    variant: vi,
                    binds: vec![],
                    body: self.emit(Stmt::Block(work)),
                });
            }
            self.branch_arms.extend(start..self.stmts.len());
            self.emit(Stmt::CasePlace(path, arms));
            return Ok(Value::Use(Operand::Unit));
        }
        let fields = match t {
            Ty::Tuple { elems, .. } => elems
                .iter()
                .enumerate()
                .map(|(i, u)| (i.to_string(), u.clone()))
                .collect(),
            Ty::Named { .. } => self.cx.struct_fields(t)?,
            _ => return Err(unsupported("a drop of an opened payload")),
        };
        for (f, u) in fields {
            if self.cleanup(&u)? {
                let call = self.payload_drop(
                    &u,
                    c::Place::Field {
                        p: Box::new(p.clone()),
                        f,
                    },
                )?;
                let x = self.temp(RTy::unit());
                self.emit(Stmt::Assign(Place::local(x), call));
            }
        }
        Ok(Value::Use(Operand::Unit))
    }

    /// A tag can affect the destructor even when it affects no field.
    /// In the package's glue the original records are still in place.
    pub(super) fn package_drop(&mut self, x: LocalId, t: &Ty) -> Result<Option<StmtId>> {
        let Ty::Any { binders, body, .. } = t else {
            return Ok(None);
        };
        if !mentions_param(body) {
            return Ok(None);
        }
        let start = self.stmts.len();
        self.names
            .insert("x".into(), Bind::Place(Place::local(x), t.clone()));
        let p = c::Place::Loc { x: "x".into() };
        let names = self
            .cx
            .any_params(binders)
            .into_iter()
            .map(|b| b.name.to_string())
            .collect::<Vec<_>>();
        self.open_package(&p, &names)?;
        let payload = c::Place::AnyPayload { p: Box::new(p) };
        let call = self.payload_drop(body, payload)?;
        let u = self.temp(RTy::unit());
        self.emit(Stmt::Assign(Place::local(u), call));
        let mut work = vec![];
        self.flush(start, &mut work);
        Ok(Some(self.emit(Stmt::Block(work))))
    }

    pub(super) fn open_package(&mut self, p: &c::Place, names: &[String]) -> Result<()> {
        let PlaceL::Whole(path, t @ Ty::Any { .. }) = self.place(p)? else {
            return Err(unsupported("a trait value"));
        };
        let RTyKind::Package(payload, _) = *self.rty(&t)? else {
            return Err(unsupported("a trait value"));
        };
        let Ty::Any { binders, .. } = t else {
            unreachable!()
        };
        // Associated equalities are also needed by normalization of
        // member results in this scope. The checker has verified them at
        // construction, so a fixed result has a concrete calling type.
        let cs: Vec<_> = names
            .iter()
            .map(|name| Ty::Param {
                name: c::Name::new(name),
            })
            .collect();
        let mut st = c::new_store();
        for ((bounds, _), (name, mut param)) in binders
            .iter()
            .zip(names.iter().zip(self.cx.any_params(&binders)))
        {
            param.name = c::Name::new(name);
            param.bounds = c::any::bounds_at(&mut st, &cs, &[], bounds);
            self.scope.push(param);
        }
        // the witnesses follow the payload, which a Phantom one lacks
        let mut offset = usize::from(payload.is_runtime());
        let mut load = |fx: &mut Self, rt| {
            let dst = fx.temp(rt);
            fx.emit(Stmt::Assign(
                Place::local(dst),
                Value::Use(Operand::Read(path.clone().field(offset))),
            ));
            offset += 1;
            dst
        };
        for (name, group) in names.iter().zip(self.cx.package_groups(&binders)?) {
            let record = load(self, byte_ptr());
            let mut tables = Vec::with_capacity(group.len());
            for family in group {
                let id = load(self, RTy::ptr(RTy::table(&family)));
                tables.push((family.to_string(), id));
            }
            let rt = RTy::ptr(RTy::record(0));
            let layout = self.temp(rt);
            let pid = self.type_id(rt);
            self.emit(Stmt::Assign(
                Place::local(layout),
                Value::PointerCast(Operand::Read(Place::local(record)), pid),
            ));
            self.opened.push(Opened {
                name: name.clone(),
                record,
                layout,
                tables,
            });
        }
        Ok(())
    }
}

/// The runtime table type identifies its layout only. Keep the application
/// alongside the pointer until the call or projection has selected a slot.
struct TableSlot {
    param: String,
    bound: c::Bound,
    local: LocalId,
}

/// The state of a shared body.
pub(super) struct Shared {
    /// The size and alignment of each type parameter, loaded from its
    /// record on entry.
    params: FxMap<String, (Operand, Operand)>,
    /// The record of each type parameter: a byte pointer.
    records: FxMap<c::Name, LocalId>,
    /// The records made on entry for dynamic types that are not a type
    /// parameter, as byte pointers.
    built: Vec<(Ty, Operand)>,
    tables: Vec<TableSlot>,
    /// The types that the caller told the layout of, each with a pointer to its words.
    given: Vec<(Ty, LocalId)>,
    /// Where a dynamic result is written.
    out: Option<(LocalId, Ty)>,
    /// The slot stack's top on entry.
    mark: LocalId,
    /// The statements run on entry, in order, and every statement they
    /// contain: `flush` leaves them out of the block being built.
    pub(super) prologue: Vec<StmtId>,
    pub(super) prologue_ids: HashSet<usize>,
    /// The layouts computed so far (a core type is not hashable).
    layouts: Vec<(Ty, Rc<Layout>)>,
    /// The spare values of the dynamic types asked about so far.
    spares: Vec<(Ty, [Operand; 5])>,
    /// The runtime result of a body whose result is concrete.
    result: RTy,
}

/// The layout of a dynamic type, as operands computed on entry.
struct Layout {
    size: Operand,
    align: Operand,
    /// The offset of each field of a struct or tuple; none for a logical one.
    fields: Vec<Option<Operand>>,
    /// The offsets of each variant's payload fields, for an enum.
    variants: Vec<Vec<Option<Operand>>>,
    /// What an enum around one knows of an enum ([`Fx::spares`]).
    spares: [Operand; 5],
    tag: Tag,
}

/// What the layout of a struct or a tuple goes by.
struct Product {
    fields: Vec<Ty>,
    /// The fields that have a runtime form.
    some: Vec<usize>,
    /// Whether the fields lie as they are declared (`layout.repr`).
    fixed: bool,
    align: Option<u64>,
}

/// How an enum says which variant it is.
enum Tag {
    /// A type that isn't an enum, or a union.
    None,
    /// By a declared tag at offset 0, of this many bits and these values.
    Declared { bits: u32, values: Vec<u64> },
    /// As the words at this place say ([`super::enum_layout`]). `starts` are
    /// those of the variants' headers.
    Computed {
        table: Place,
        at: Operand,
        bytes: Operand,
        starts: Vec<usize>,
    },
}

impl Layout {
    fn of(size: Operand, align: Operand) -> Self {
        Self {
            size,
            align,
            fields: vec![],
            variants: vec![],
            spares: NO_SPARES,
            tag: Tag::None,
        }
    }
    fn tag_value(&self, v: usize) -> Operand {
        match &self.tag {
            Tag::Declared { bits, values } => match (*bits, values[v]) {
                (32, n) => Operand::U32(n as u32),
                (bits, n) => Operand::Integer {
                    bits,
                    signed: false,
                    value: crate::IntegerValue::Unsigned(n.into()),
                },
            },
            _ => u64_const(v as u64),
        }
    }
}

/// Of a type without spare values that has values.
const NO_SPARES: [Operand; 5] = [const { u64_const(0) }; 5];

pub(crate) const fn u64_const(n: u64) -> Operand {
    Operand::Integer {
        bits: 64,
        signed: false,
        value: crate::IntegerValue::Unsigned(n as u128),
    }
}

/// How many words a record has in front of the records of type arguments: the
/// size, the alignment, the drop entry, [`Spare::ALL`] and [`integer`].
pub(crate) const RECORD: usize = 9;
/// Where [`integer`] is among them.
const INTEGER: usize = 8;

/// Which integer type `t` is, from 1 to 12, or 0 for any other type: a struct may
/// bound a number whose type is a type parameter (`core.check.spare`).
pub(crate) fn integer(t: &Ty) -> u64 {
    let Ty::Int {
        width,
        signed,
        size,
    } = t
    else {
        return 0;
    };
    let Some(i) = (INTEGERS.iter()).position(|w| *w == (!size).then_some(*width)) else {
        return 0;
    };
    i as u64 + if *signed { 1 } else { 7 }
}

/// The widths of the integer types, in the order of their numbers, none for that
/// of a pointer. The signed ones come first.
const INTEGERS: [Option<u32>; 6] = [Some(8), Some(16), Some(32), Some(64), Some(128), None];

/// The integer type with this number, where a pointer has `word` bits.
fn integer_at(n: u64, word: u32) -> Ty {
    let width = INTEGERS[(n - 1) as usize % 6];
    Ty::Int {
        width: width.unwrap_or(word),
        signed: n <= 6,
        size: width.is_none(),
    }
}

pub(crate) fn byte_ptr() -> RTy {
    RTy::ptr(RTy::int(8, false))
}

/// Whether a type mentions a type parameter.
pub(super) fn mentions_param(t: &Ty) -> bool {
    super::super::ty::any_component(t, &|u| matches!(u, Ty::Param { .. }))
}

/// The runtime type of a parameter or result in the shared ABI: a byte
/// pointer for a dynamic type, else its own.
fn abi_rty(cx: &Cx<'_>, t: &Ty) -> Result<RTy> {
    if mentions_param(t) {
        Ok(byte_ptr())
    } else {
        cx.rty(t)
    }
}

/// The function-pointer type of an entry of the member tables of `trait`: the
/// shared ABI of the member's signature, its receiver `Self` the one dynamic
/// type, after the table that the entry was read from.
pub(crate) fn thunk_abi(cx: &Cx<'_>, r#trait: &str, sig: &c::FnSig) -> Result<RTy> {
    // A generic member's entry takes its own type parameters as a shared
    // body does: their records, then their bounds' member tables.
    let mut ps = vec![(Mode::Value, RTy::ptr(RTy::table(r#trait)))];
    for _ in &sig.type_params {
        ps.push((Mode::Value, byte_ptr()));
    }
    for p in &sig.type_params {
        for b in bound_tables(cx, p) {
            ps.push((Mode::Value, RTy::ptr(RTy::table(&b))));
        }
    }
    for (_, (mode, t)) in &sig.params {
        let rt = abi_rty(cx, t)?;
        if !rt.is_runtime() {
            continue;
        }
        let mode = if mentions_param(t) {
            Mode::Value
        } else {
            super::super::link::mode(*mode)
        };
        ps.push((mode, rt));
    }
    let FnResult::Owned { ty } = &sig.ret else {
        return Err(unsupported(
            "a trait member that returns places, through a bound",
        ));
    };
    let ret = if mentions_param(ty) {
        ps.push((Mode::Value, byte_ptr()));
        RTy::unit()
    } else {
        cx.rty(ty)?
    };
    Ok(RTy::fn_ptr(ps, ret))
}

/// The run-time result of a shared body that yields places declared
/// `components`: per place, a byte pointer where its declared type is
/// generic, a typed pointer where it is concrete and has bytes; one bare,
/// several in a tuple.
pub(crate) fn shared_places_rty(cx: &Cx<'_>, components: &[(bool, Ty)]) -> Result<RTy> {
    let mut ptrs = vec![];
    for (_, t) in components {
        if mentions_param(t) {
            ptrs.push(byte_ptr());
            continue;
        }
        let rt = cx.rty(t)?;
        if rt.is_runtime() {
            ptrs.push(RTy::ptr(rt));
        }
    }
    Ok(match ptrs.len() {
        1 => ptrs.pop().unwrap(),
        _ => RTy::tuple(ptrs),
    })
}

/// One place yielded through the shared ABI, as its caller sees it.
enum Yielded {
    /// A typed pointer to it.
    Typed(LocalId),
    /// A byte pointer to it: its type is dynamic for the caller.
    Dyn(LocalId),
    /// It has no bytes.
    Erased,
}

impl Fx<'_, '_> {
    fn sh(&mut self) -> &mut Shared {
        self.shared.as_mut().expect("a shared body")
    }

    fn opened_layout(&self, t: &Ty) -> bool {
        !self.opened.is_empty()
            && super::super::ty::any_component(
                t,
                &|u| matches!(u,Ty::Param{name} if self.opened_witness(name).is_some()),
            )
    }

    /// Whether `t` is dynamic in the body being lowered.
    pub(super) fn is_dyn(&self, t: &Ty) -> bool {
        (self.shared.is_some() && mentions_param(t))
            || (self.opened_layout(t)
                && !self
                    .cx
                    .inline
                    .get_or_init(|| c::any::InlineParameters::new(self.cx.p))
                    .fixed(t))
    }

    /// A statement run on entry.
    fn entry(&mut self, s: Stmt) -> StmtId {
        let id = self.emit(s);
        // Layout calculations that depend on an opening must run at
        // the use site, after its witness record has been loaded.
        if !self.opened.is_empty() {
            return id;
        }
        let sh = self.sh();
        sh.prologue.push(id);
        sh.prologue_ids.insert(id.0);
        id
    }

    /// A statement inside one run on entry.
    fn entry_child(&mut self, s: Stmt) -> StmtId {
        let id = self.emit(s);
        if !self.opened.is_empty() {
            self.branch_arms.insert(id.0);
        } else {
            self.sh().prologue_ids.insert(id.0);
        }
        id
    }

    /// `v`, a `usize`, in a temporary set on entry.
    fn entry_u64(&mut self, v: Value) -> Operand {
        let t = self.temp(self.cx.usize_rty());
        self.entry(Stmt::Assign(Place::local(t), v));
        Operand::Read(Place::local(t))
    }

    fn add(&mut self, a: Operand, b: Operand) -> Operand {
        self.entry_u64(Value::Prim(Op::Add, Overflow::Checked, a, b))
    }

    /// `n` rounded up to a multiple of `a`, a power of two.
    fn align_up(&mut self, n: Operand, a: Operand) -> Operand {
        let up = self.add(n, a.clone());
        let up = self.entry_u64(Value::Prim(
            Op::Sub,
            Overflow::Wrapping,
            up,
            self.cx.usize_const(1),
        ));
        let mask = self.entry_u64(Value::Prim(
            Op::Sub,
            Overflow::Wrapping,
            self.cx.usize_const(0),
            a,
        ));
        self.entry_u64(Value::Prim(Op::BitAnd, Overflow::Checked, up, mask))
    }

    fn max(&mut self, a: Operand, b: Operand) -> Operand {
        let t = self.temp(self.cx.usize_rty());
        let less = self.temp(RTy::bool());
        self.entry(Stmt::Assign(
            Place::local(less),
            Value::Prim(Op::Lt, Overflow::Checked, a.clone(), b.clone()),
        ));
        let yes = self.entry_child(Stmt::Assign(Place::local(t), Value::Use(b)));
        let no = self.entry_child(Stmt::Assign(Place::local(t), Value::Use(a)));
        self.entry(Stmt::If(Operand::Read(Place::local(less)), yes, no));
        Operand::Read(Place::local(t))
    }

    /// `yes` where `c` holds and `no` elsewhere, set on entry.
    fn select(&mut self, c: Operand, yes: Operand, no: Operand, rt: RTy) -> Operand {
        let t = self.temp(rt);
        let yes = self.entry_child(Stmt::Assign(Place::local(t), Value::Use(yes)));
        let no = self.entry_child(Stmt::Assign(Place::local(t), Value::Use(no)));
        self.entry(Stmt::If(c, yes, no));
        Operand::Read(Place::local(t))
    }

    fn select_word(&mut self, c: &Operand, yes: Operand, no: Operand) -> Operand {
        self.select(c.clone(), yes, no, self.cx.usize_rty())
    }

    /// What [`Spare::ALL`] says of a type.
    fn spares(&mut self, t: &Ty) -> Result<[Operand; 5]> {
        if !self.is_dyn(t) {
            let rt = self.rty(t)?;
            return Ok(match rt.is_runtime() {
                true => self.spares_of(rt),
                false => NO_SPARES,
            });
        }
        if let Some((_, s)) = self
            .shared
            .as_ref()
            .filter(|_| self.opened.is_empty())
            .and_then(|s| s.spares.iter().find(|(u, _)| u == t))
        {
            return Ok(s.clone());
        }
        let u64t = RTy::int(64, false);
        let s = match t {
            Ty::Param { .. } => {
                let r = self.record(t)?;
                let r = self.entry_record(r);
                [3, 4, 5, 6, 7].map(|i| self.entry_read(r.clone().field(i), u64t))
            }
            Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } => {
                let Some(Ty::Param { name: p }) = args.first() else {
                    return Err(unsupported("an associated type of a generic type"));
                };
                let (table, at) = self.assoc_entry(p, r#trait, &args[1..], name)?;
                let table = Place::local(table).deref();
                [3, 4, 5, 6, 7].map(|i| self.entry_read(table.clone().field(at + i), u64t))
            }
            // the address comes first
            Ty::Ptr { .. } | Ty::Static { .. } | Ty::FnPtr { .. } | Ty::ExternFn { .. } => {
                self.spares_of(byte_ptr())
            }
            Ty::Array { elem, len } if number(len)? > 0 => self.spares(elem)?,
            Ty::Tuple { .. } => self.product_spares(t)?,
            Ty::Named { name, .. } if let Some(d) = declared(&self.cx.p.structs, name) => {
                let all = self.product_spares(t)?;
                match (&d.cell, all) {
                    (None, all) => all,
                    // what lies in a cell gives no spare values (`cell.bytes`)
                    (Some(_), [.., never]) => {
                        let [at, bytes, first, last, _] = NO_SPARES;
                        [at, bytes, first, last, never]
                    }
                }
            }
            Ty::Named { .. } => self.layout(t)?.spares.clone(),
            _ => NO_SPARES,
        };
        if self.opened.is_empty() {
            self.sh().spares.push((t.clone(), s.clone()));
        }
        Ok(s)
    }

    /// The spare values that the proofs of the struct `t` leave its field `f` of
    /// type `ft` (`layout.spare.read`), or `None` where its type says them. Where
    /// the type is known only at run time, the record says which integer it is.
    fn bounded_spares(
        &mut self,
        t: &Ty,
        d: &c::StructDecl,
        f: &str,
        ft: &Ty,
    ) -> Result<Option<[Operand; 5]>> {
        use c::conditions::Read;
        let words = |s: proverb_target::layout::Spare| [s.first as u64, s.last as u64];
        match self.cx.bounded_number(d, t, f, ft) {
            Read::Nothing => return Ok(None),
            Read::Spare(None) => return Ok(Some(NO_SPARES)),
            Read::Spare(Some(s)) => {
                let [first, last] = words(s).map(u64_const);
                let bytes = u64_const(s.bytes.into());
                return Ok(Some([u64_const(0), bytes, first, last, u64_const(0)]));
            }
            Read::Open => {}
        }
        // an integer has no spare values of its own
        let [at, mut bytes, mut first, mut last, never] = self.spares(ft)?;
        let word = self.cx.target.pointer_width.bits();
        let mut rows = vec![];
        for n in 1..=12 {
            match self.cx.bounded_number(d, t, f, &integer_at(n, word)) {
                Read::Open => return Err(unsupported("an unsubstituted const parameter")),
                Read::Spare(Some(s)) => rows.push((n, words(s))),
                _ => {}
            }
        }
        if rows.is_empty() {
            return Ok(None);
        }
        let (size, _) = self.witness(ft)?;
        let size = self.wide(size);
        let integer = self.integer(ft)?;
        // most often they are the same for each
        let tests = match rows.len() == 12 && rows.iter().all(|r| r.1 == rows[0].1) {
            true => vec![(Op::Ne, 0, rows[0].1)],
            false => rows.into_iter().map(|(n, s)| (Op::Eq, n, s)).collect(),
        };
        for (op, n, words) in tests {
            let c = self.temp(RTy::bool());
            let test = Value::Prim(op, Overflow::Checked, integer.clone(), u64_const(n));
            self.entry(Stmt::Assign(Place::local(c), test));
            let c = Operand::Read(Place::local(c));
            let u64t = RTy::int(64, false);
            let [a, b] = words.map(u64_const);
            bytes = self.select(c.clone(), size.clone(), bytes, u64t);
            first = self.select(c.clone(), a, first, u64t);
            last = self.select(c, b, last, u64t);
        }
        Ok(Some([at, bytes, first, last, never]))
    }

    /// Which integer type `t` is ([`integer`]).
    fn integer(&mut self, t: &Ty) -> Result<Operand> {
        let u64t = RTy::int(64, false);
        Ok(match t {
            Ty::Param { .. } if self.is_dyn(t) => {
                let r = self.record(t)?;
                let r = self.entry_record(r);
                self.entry_read(r.field(INTEGER), u64t)
            }
            Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } if self.is_dyn(t) => {
                let Some(Ty::Param { name: p }) = args.first() else {
                    return Err(unsupported("an associated type of a generic type"));
                };
                let (table, at) = self.assoc_entry(p, r#trait, &args[1..], name)?;
                let table = Place::local(table).deref();
                self.entry_read(table.field(at + INTEGER), u64t)
            }
            Ty::Param { .. } | Ty::Assoc { .. } if self.shared.is_some() => {
                return Err(unsupported("which integer type a type parameter is"));
            }
            _ => u64_const(integer(t)),
        })
    }

    fn spares_of(&mut self, rt: RTy) -> [Operand; 5] {
        let id = self.type_id(rt);
        Spare::ALL.map(|part| Operand::SpareOf(id, part))
    }

    /// The fields of the struct or the tuple `t`.
    fn product(&mut self, t: &Ty) -> Result<Product> {
        let (fields, decl) = match t {
            Ty::Tuple { elems, .. } => (elems.to_vec(), None),
            Ty::Named { name, .. } => {
                let fields = self.cx.struct_fields(t)?;
                let fields = fields.into_iter().map(|f| f.1).collect();
                (fields, declared(&self.cx.p.structs, name))
            }
            _ => unreachable!("a struct or a tuple"),
        };
        let mut some = vec![];
        for (i, t) in fields.iter().enumerate() {
            if self.has_form(t)? {
                some.push(i);
            }
        }
        Ok(Product {
            fields,
            some,
            fixed: decl.is_some_and(|d| d.fixed_layout),
            align: self.cx.declared_align(t),
        })
    }

    /// The spare values of each field of `t` where its type doesn't say them.
    fn known(&mut self, t: &Ty) -> Result<Vec<Option<[Operand; 5]>>> {
        let Ty::Named { name, .. } = t else {
            return Ok(vec![]);
        };
        let d = declared(&self.cx.p.structs, name).expect("a struct");
        let fields = self.cx.struct_fields(t)?;
        (fields.iter())
            .map(|(f, ft)| self.bounded_spares(t, d, f, ft))
            .collect()
    }

    /// The spare values of the fields of a struct or a tuple.
    fn product_spares(&mut self, t: &Ty) -> Result<[Operand; 5]> {
        if let Some(form) = self.form(t)? {
            return Ok(match form.is_runtime() {
                true => self.spares_of(form),
                false => NO_SPARES,
            });
        }
        let product = self.product(t)?;
        Ok(match product.some[..] {
            [] => NO_SPARES,
            [i] => {
                let known = self.known(t)?;
                match known.into_iter().nth(i).flatten() {
                    Some(s) => s,
                    None => self.spares(&product.fields[i])?,
                }
            }
            _ if product.fixed => {
                let known = self.known(t)?;
                self.ordered(product, &known)?.spares
            }
            _ => self.layout(t)?.spares.clone(),
        })
    }

    /// The layout of a struct or a tuple, by the same function.
    fn ordered(&mut self, p: Product, known: &[Option<[Operand; 5]>]) -> Result<Layout> {
        let l = self.computed(&[p.fields], known, p.fixed, p.align.unwrap_or(1))?;
        Ok(Layout {
            fields: l.variants.into_iter().next().unwrap_or_default(),
            variants: vec![],
            tag: Tag::None,
            ..l
        })
    }

    /// The layout of an enum with these variants, by the one function that
    /// computes them ([`super::enum_layout`]). `known` has the spare values of the
    /// fields of the first one, where their types don't say them. A struct is its
    /// only variant, which may have its fields as declared (`fixed`) and an
    /// alignment of its own.
    fn computed(
        &mut self,
        variants: &[Vec<Ty>],
        known: &[Option<[Operand; 5]>],
        fixed: bool,
        align: u64,
    ) -> Result<Layout> {
        use super::enum_layout::{DECLARED, HEADER, PART, result as r};
        let (zero, one) = (u64_const(0), u64_const(1));
        let mut words = vec![zero.clone(); r::WORDS];
        for (v, ts) in variants.iter().enumerate() {
            let h = words.len();
            words.extend(vec![zero.clone(); HEADER]);
            for (i, t) in ts.iter().enumerate() {
                if !self.has_form(t)? {
                    // as large as a field without bytes, in its own place
                    words.extend([zero.clone(), one.clone()]);
                    words.extend(NO_SPARES);
                    continue;
                }
                let (size, align) = self.witness(t)?;
                words.extend([self.wide(size), self.wide(align)]);
                words.extend(match known.get(i).filter(|_| v == 0) {
                    Some(Some(s)) => s.clone(),
                    _ => self.spares(t)?,
                });
            }
            words[h] = u64_const(((words.len() - h - HEADER) / PART) as u64);
            words[h + 2] = u64_const(align);
            words[h + DECLARED] = u64_const(fixed.into());
        }
        let array = RTy::array(RTy::int(64, false), words.len() as u64);
        let table = self.temp(array);
        self.entry(Stmt::Assign(Place::local(table), Value::Array(words)));
        let address = self.entry_byte_cast(Value::Address(Place::local(table)), array);
        let key = InstanceKey::EnumLayout;
        let callee = self.callee_id(ENUM_LAYOUT, vec![], vec![], key);
        let unit = self.temp(RTy::unit());
        let n = u64_const(variants.len() as u64);
        let args = vec![Arg::Value(n), Arg::Value(address)];
        self.entry(Stmt::Assign(Place::local(unit), Value::Call(callee, args)));
        self.told(Place::local(table), variants)
    }

    /// The layout of an enum with these variants, whose words are at `table`.
    fn told(&mut self, table: Place, variants: &[Vec<Ty>]) -> Result<Layout> {
        use super::enum_layout::{HEADER, PART, result as r};
        let word = |i: usize| Operand::Read(table.clone().element(Index::Literal(i as u64)));
        let (mut starts, mut all, mut next) = (vec![], vec![], r::WORDS);
        for ts in variants {
            starts.push(next);
            next += HEADER;
            let mut at = vec![];
            for t in ts {
                at.push(match self.has_form(t)? {
                    true => Some(self.narrow(word(next))),
                    false => None,
                });
                next += PART;
            }
            all.push(at);
        }
        Ok(Layout {
            size: self.narrow(word(0)),
            align: self.narrow(word(1)),
            fields: vec![],
            variants: all,
            spares: [2, 3, 4, 5, 6].map(word),
            tag: Tag::Computed {
                at: self.narrow(word(r::AT)),
                bytes: self.narrow(word(r::BYTES)),
                table,
                starts,
            },
        })
    }

    /// The words that the caller told of the layout of `t`.
    fn given(&self, t: &Ty) -> Option<Place> {
        let given = &self.shared.as_ref()?.given;
        let (_, l) = given.iter().find(|(u, _)| u == t)?;
        Some(Place::local(*l).deref())
    }

    /// The address of the words of each layout that a callee gets, at its type
    /// arguments.
    fn layout_args(&mut self, sig: &SharedSig, s: &Subst, es: &EvSubst) -> Result<Vec<Operand>> {
        let scope = self.scope.clone();
        let close = |cx: &Cx<'_>, t| cx.close_ev(t, s, es, &sig.type_params, &scope);
        let types: Vec<Ty> = sig.layouts.iter().map(|t| close(self.cx, t)).collect();
        let address = |t: &Ty| {
            let words = words_rty(self.cx, t)?;
            if !mentions_param(t) {
                return Ok(self.static_table(Table::Enum, t, words, None).0);
            }
            let given = self.shared.as_ref().map_or(&[][..], |s| &s.given);
            if let Some((_, l)) = given.iter().find(|(u, _)| u == t) {
                return Ok(Operand::Read(Place::local(*l)));
            }
            let layout = self.layout(t)?;
            let table = match &layout.tag {
                Tag::Computed { table, .. } => table.clone(),
                _ => Place::local(self.product_table(&layout, words)),
            };
            let to = self.temp(RTy::ptr(words));
            self.entry(Stmt::Assign(Place::local(to), Value::Address(table)));
            Ok(Operand::Read(Place::local(to)))
        };
        types.iter().map(address).collect()
    }

    /// The words of the layout of a struct or a tuple, in a temporary.
    fn product_table(&mut self, l: &Layout, words: RTy) -> LocalId {
        let zero = self.cx.usize_const(0);
        let offsets = l.fields.iter().map(|f| f.clone().unwrap_or(zero.clone()));
        let offsets = offsets.collect();
        let table = self.temp(words);
        let parts = [l.size.clone(), l.align.clone()].into_iter();
        for (i, part) in parts.chain(l.spares.clone()).enumerate() {
            self.entry(Stmt::Assign(Place::local(table).field(i), Value::Use(part)));
        }
        let last = Place::local(table).field(7);
        self.entry(Stmt::Assign(last, Value::Array(offsets)));
        table
    }

    /// A `usize` as a `u64`, and the other way, on entry.
    fn wide(&mut self, o: Operand) -> Operand {
        self.entry_convert(o, RTy::int(64, false))
    }
    fn narrow(&mut self, o: Operand) -> Operand {
        self.entry_convert(o, self.cx.usize_rty())
    }
    fn entry_convert(&mut self, o: Operand, to: RTy) -> Operand {
        let v = match self.cx.target.pointer_width.bits() {
            64 => Value::Use(o),
            _ => Value::Convert(Overflow::Checked, o, self.type_id(to)),
        };
        let t = self.temp(to);
        self.entry(Stmt::Assign(Place::local(t), v));
        Operand::Read(Place::local(t))
    }

    /// Whether a value of the type has a runtime form, whatever its size.
    fn has_form(&self, t: &Ty) -> Result<bool> {
        Ok(self.is_dyn(t) || self.rty(t)?.is_runtime())
    }

    /// The size and alignment of a type: constants for a concrete one.
    pub(super) fn witness(&mut self, t: &Ty) -> Result<(Operand, Operand)> {
        if let Ty::Param { name } = t {
            if let Some(w) = self.opened_witness(name) {
                let p = Place::local(w.layout).deref();
                return Ok((Operand::Read(p.clone().field(0)), Operand::Read(p.field(1))));
            }
            return self
                .sh()
                .params
                .get(name.as_str())
                .cloned()
                .ok_or_else(|| unsupported("a type parameter of another function"));
        }
        if let Ty::Assoc {
            r#trait,
            name,
            args,
            ..
        } = t
            && let Some(Ty::Param { name: p }) = args.first()
        {
            if let Some((_, l)) = self
                .shared
                .as_ref()
                .filter(|_| self.opened.is_empty())
                .and_then(|s| s.layouts.iter().find(|(u, _)| u == t))
            {
                return Ok((l.size.clone(), l.align.clone()));
            }
            // From the member table of the bound, read once on entry.
            let (table, at) = self.assoc_entry(p, r#trait, &args[1..], name)?;
            let entry = Place::local(table).deref();
            let size = self.entry_u64(Value::Use(Operand::Read(entry.clone().field(at))));
            let align = self.entry_u64(Value::Use(Operand::Read(entry.field(at + 1))));
            let l = Layout::of(size.clone(), align.clone());
            if self.opened.is_empty() {
                self.sh().layouts.push((t.clone(), Rc::new(l)));
            }
            return Ok((size, align));
        }
        if self.is_dyn(t) {
            let l = self.layout(t)?;
            return Ok((l.size.clone(), l.align.clone()));
        }
        let rt = self.rty(t)?;
        if !rt.is_runtime() {
            return Ok((self.cx.usize_const(0), self.cx.usize_const(1)));
        }
        let id = self.type_id(rt);
        Ok((Operand::SizeOf(id), Operand::AlignOf(id)))
    }

    /// The member table of the bound `trait` of the type parameter `p`, and
    /// the position in it of the entries of its associated type `name`: its
    /// size, its alignment, the drop entry of its record and its spare values.
    fn assoc_entry(
        &self,
        p: &str,
        r#trait: &str,
        args: &[Ty],
        name: &str,
    ) -> Result<(LocalId, usize)> {
        let table = self
            .bound_table(p, r#trait, args)
            .ok_or_else(|| unsupported("an associated type through a bound not declared"))?;
        let at = runtime_members(self.cx, r#trait)?.len()
            + RECORD
                * trait_decl(self.cx, r#trait)?
                    .assocs
                    .iter()
                    .position(|a| a == name)
                    .ok_or_else(|| unsupported("an associated type its trait does not declare"))?;
        Ok((table, at))
    }

    fn form(&self, t: &Ty) -> Result<Option<RTy>> {
        form(self.cx, t, &|t| self.is_dyn(t))
    }

    /// The layout of a struct or a tuple that has a [`form`].
    fn formed(&mut self, t: &Ty, form: RTy) -> Result<Layout> {
        let p = self.product(t)?;
        let zero = self.cx.usize_const(0);
        if !form.is_runtime() {
            return Ok(Layout {
                fields: (0..p.fields.len())
                    .map(|i| p.some.contains(&i).then(|| zero.clone()))
                    .collect(),
                ..Layout::of(zero.clone(), self.cx.usize_const(1))
            });
        }
        let id = self.type_id(form);
        let (mut fields, mut next) = (vec![], 0);
        for (i, t) in p.fields.iter().enumerate() {
            let lies = self.form(t)?.is_some_and(|f| f.is_runtime());
            fields.push(match lies {
                true => Some(Operand::OffsetOf(id, next)),
                false => p.some.contains(&i).then(|| zero.clone()),
            });
            next += usize::from(lies);
        }
        Ok(Layout {
            fields,
            spares: Spare::ALL.map(|part| Operand::SpareOf(id, part)),
            ..Layout::of(Operand::SizeOf(id), Operand::AlignOf(id))
        })
    }

    /// The layout of a struct or a tuple. Only the one function knows the order
    /// of several fields.
    fn product_layout(&mut self, t: &Ty) -> Result<Layout> {
        if let Some(form) = self.form(t)? {
            return self.formed(t, form);
        }
        if let Some(words) = self.given(t) {
            let fields = match t {
                Ty::Tuple { elems, .. } => elems.to_vec(),
                _ => (self.cx.struct_fields(t)?.into_iter())
                    .map(|f| f.1)
                    .collect(),
            };
            let word = |i| Operand::Read(words.clone().field(i));
            let mut at = vec![];
            for (i, t) in fields.iter().enumerate() {
                let offset = words.clone().field(7).element(Index::Literal(i as u64));
                at.push(self.has_form(t)?.then_some(Operand::Read(offset)));
            }
            return Ok(Layout {
                fields: at,
                spares: [2, 3, 4, 5, 6].map(word),
                ..Layout::of(word(0), word(1))
            });
        }
        let p = self.product(t)?;
        if p.some.len() > 1 && !p.fixed {
            let known = self.known(t)?;
            return self.ordered(p, &known);
        }
        let l = self.tuple_layout(&p.fields)?;
        Ok(match p.align {
            Some(n) => self.raised(l, n),
            None => l,
        })
    }

    /// Fields in order, each at the next multiple of its alignment.
    fn tuple_layout(&mut self, ts: &[Ty]) -> Result<Layout> {
        let mut size = self.cx.usize_const(0);
        let mut align = self.cx.usize_const(1);
        let mut fields = vec![];
        for t in ts {
            if !self.has_form(t)? {
                fields.push(None);
                continue;
            }
            let (s, a) = self.witness(t)?;
            let at = self.align_up(size, a.clone());
            fields.push(Some(at.clone()));
            size = self.add(at, s);
            align = self.max(align, a);
        }
        let size = self.align_up(size, align.clone());
        Ok(Layout {
            fields,
            ..Layout::of(size, align)
        })
    }

    /// A struct's layout at its declared alignment `n`, which one without
    /// bytes does not have (`layout.repr.align`).
    fn raised(&mut self, l: Layout, n: u64) -> Layout {
        let empty = self.temp(RTy::bool());
        self.entry(Stmt::Assign(
            Place::local(empty),
            Value::Prim(
                Op::Eq,
                Overflow::Checked,
                l.size.clone(),
                self.cx.usize_const(0),
            ),
        ));
        let raised = self.max(l.align.clone(), self.cx.usize_const(n));
        let align = self.select_word(&Operand::Read(Place::local(empty)), l.align, raised);
        Layout {
            size: self.align_up(l.size, align.clone()),
            align,
            ..l
        }
    }

    /// The layout of a union (`types.union`), or of an enum with a declared
    /// tag of these bits and values: a struct of C of the tag and a union.
    fn c_union(&mut self, types: &[Vec<Ty>], tag: Option<(u32, Vec<u64>)>) -> Result<Layout> {
        let mut payloads = vec![];
        for ts in types {
            payloads.push(self.tuple_layout(ts)?);
        }
        let mut size = self.cx.usize_const(0);
        let mut align = self.cx.usize_const(1);
        for p in &payloads {
            size = self.max(size, p.size.clone());
            align = self.max(align, p.align.clone());
        }
        let Some((bits, values)) = tag else {
            // A union stores no tag: its payloads start at 0.
            return Ok(Layout {
                variants: payloads.into_iter().map(|p| p.fields).collect(),
                ..Layout::of(self.align_up(size, align.clone()), align)
            });
        };
        let bytes = self.cx.usize_const(u64::from(bits / 8));
        let own = self.cx.p.scalar_align.int(bits);
        let start = self.align_up(bytes, align.clone());
        let align = self.max(self.cx.usize_const(own.into()), align);
        let end = self.add(start.clone(), size);
        let size = self.align_up(end, align.clone());
        let mut variants = vec![];
        for p in payloads {
            let at = p.fields.into_iter();
            variants.push(
                at.map(|f| f.map(|at| self.add(at, start.clone())))
                    .collect(),
            );
        }
        Ok(Layout {
            variants,
            tag: Tag::Declared { bits, values },
            ..Layout::of(size, align)
        })
    }

    /// The layout of a dynamic pointer, struct, tuple or enum, computed on entry once.
    fn layout(&mut self, t: &Ty) -> Result<Rc<Layout>> {
        if let Some((_, l)) = self
            .shared
            .as_ref()
            .filter(|_| self.opened.is_empty())
            .and_then(|s| s.layouts.iter().find(|(u, _)| u == t))
        {
            return Ok(l.clone());
        }
        let l = match t {
            // The address and the length of a slice.
            Ty::Static { target } if matches!(**target, Ty::Slice { .. }) => {
                let id = self.type_id(byte_ptr());
                Layout::of(
                    self.add(Operand::SizeOf(id), Operand::SizeOf(id)),
                    Operand::AlignOf(id),
                )
            }
            // The pointee or the signature varies, but a pointer always occupies
            // a word.
            Ty::Ptr { .. } | Ty::Static { .. } | Ty::FnPtr { .. } => {
                let id = self.type_id(byte_ptr());
                Layout::of(Operand::SizeOf(id), Operand::AlignOf(id))
            }
            // A shared body receives the element witness. Array elements
            // have no intervening padding. The empty array has alignment
            // one, irrespective of the element.
            Ty::Array {
                elem,
                len: c::Len::Lit { n },
            } => {
                let (size, align) = if *n == 0 {
                    (self.cx.usize_const(0), self.cx.usize_const(1))
                } else {
                    let (stride, align) = self.witness(elem)?;
                    let bytes = self.entry_u64(Value::Prim(
                        Op::Mul,
                        Overflow::Checked,
                        stride,
                        self.cx.usize_const(*n),
                    ));
                    (bytes, align)
                };
                Layout::of(size, align)
            }
            Ty::Tuple { .. } => self.product_layout(t)?,
            Ty::Array { elem, len } => {
                let (stride, align) = self.witness(elem)?;
                let count = self.cx.usize_const(number(len)?);
                let size = self.entry_u64(Value::Prim(Op::Mul, Overflow::Checked, stride, count));
                Layout::of(size, align)
            }
            Ty::Named { name, .. } if declared(&self.cx.p.structs, name).is_some() => {
                self.product_layout(t)?
            }
            Ty::Named { name, .. } if declared(&self.cx.p.enums, name).is_some() => {
                let types: Vec<Vec<Ty>> =
                    self.cx.enum_variants(t)?.into_iter().map(|v| v.1).collect();
                let decl = declared(&self.cx.p.enums, name).expect("enum");
                let bits = match decl.tag {
                    Some(Ty::Int { width, .. }) => Some(width),
                    Some(_) => return Err(unsupported("a tag that is not an integer")),
                    None => None,
                };
                if decl.union || bits.is_some() {
                    let values = decl.tag_values.clone();
                    self.c_union(&types, bits.map(|bits| (bits, values)))?
                } else {
                    match self.given(t) {
                        Some(words) => self.told(words, &types)?,
                        None => self.computed(&types, &[], false, 1)?,
                    }
                }
            }
            _ => return Err(unsupported("a value of this generic type in a shared body")),
        };
        let l = Rc::new(l);
        if self.opened.is_empty() {
            self.sh().layouts.push((t.clone(), l.clone()));
        }
        Ok(l)
    }

    /// A slot for a dynamic local, made on entry.
    pub(super) fn dyn_slot(&mut self, x: &str, t: &Ty) -> Result<LocalId> {
        let (size, align) = self.witness(t)?;
        let l = self.new_local(x, byte_ptr());
        let slot = Stmt::Assign(Place::local(l), Value::Slot(size, align));
        if !self.opened.is_empty() {
            // The record only exists after the open. Allocating on entry
            // would use an uninitialized size and alignment.
            let mark = self.temp(self.cx.usize_rty());
            self.emit(Stmt::Assign(Place::local(mark), Value::SlotMark));
            self.opened_marks.push(mark);
            self.emit(slot);
        } else {
            self.entry(slot);
        }
        Ok(l)
    }

    /// A pointer `at` bytes past the address in local `l`, of type `*rt`.
    fn offset(&mut self, l: LocalId, at: Operand, rt: RTy) -> LocalId {
        let tmp = self.temp(RTy::ptr(rt));
        self.emit(Stmt::Assign(
            Place::local(tmp),
            Value::Offset(Operand::Read(Place::local(l)), at),
        ));
        tmp
    }

    /// Reuse the same prologue calculation as a projection of this field.
    pub(super) fn dynamic_offset(&mut self, t: &Ty, i: usize) -> Result<Operand> {
        self.layout(t)?.fields[i]
            .clone()
            .ok_or_else(|| unsupported("an erased field has no offset"))
    }

    /// The place of field `f` of the dynamic place whose address is in `l`.
    pub(super) fn dyn_field(&mut self, l: LocalId, t: &Ty, f: &str) -> Result<PlaceL> {
        let (tys, i) = match t {
            Ty::Tuple { elems, .. } => (elems.clone(), tuple_index(f)?),
            _ => {
                let fields = self.cx.struct_fields(t)?;
                let i = fields
                    .iter()
                    .position(|(n, _)| n == f)
                    .ok_or_else(|| unsupported("a field its struct does not declare"))?;
                (fields.into_iter().map(|e| e.1).collect(), i)
            }
        };
        let ft = tys[i].clone();
        let layout = self.layout(t)?;
        let Some(at) = layout.fields[i].clone() else {
            return Ok(PlaceL::Erased(ft));
        };
        self.dyn_part(l, at, ft)
    }

    /// The place of field `j` of variant `v`'s payload of the dynamic enum
    /// of type `t` whose address is in `l`.
    pub(super) fn dyn_payload_field(
        &mut self,
        l: LocalId,
        t: &Ty,
        v: usize,
        j: usize,
    ) -> Result<PlaceL> {
        let variants = self.cx.enum_variants(t)?;
        let ft = variants[v]
            .1
            .get(j)
            .cloned()
            .ok_or_else(|| unsupported("a payload field out of range"))?;
        let layout = self.layout(t)?;
        match layout.variants[v][j].clone() {
            None => Ok(PlaceL::Erased(ft)),
            Some(at) => self.dyn_part(l, at, ft),
        }
    }

    /// The place of type `t` at `at` bytes past the address in `l`.
    pub(super) fn dyn_part(&mut self, l: LocalId, at: Operand, t: Ty) -> Result<PlaceL> {
        if self.is_dyn(&t) {
            let p = self.offset(l, at, RTy::int(8, false));
            Ok(PlaceL::Dyn(p, t))
        } else {
            let rt = self.rty(&t)?;
            let p = self.offset(l, at, rt);
            Ok(PlaceL::Whole(Place::local(p).deref(), t))
        }
    }

    /// The address of the dynamic place an operand moves or copies.
    fn dyn_source(&mut self, o: &c::Operand) -> Result<LocalId> {
        match o {
            c::Operand::Copy { p } | c::Operand::Move { p } => match self.place(p)? {
                PlaceL::Dyn(l, _) => Ok(l),
                _ => Err(unsupported("a value of a generic type that is not a place")),
            },
            _ => Err(unsupported("a constant of a generic type")),
        }
    }

    /// A runtime argument of a concrete type, as one operand.
    fn one_arg(&mut self, t: &Ty, a: &CArg) -> Result<Operand> {
        let mut out = vec![];
        self.arg(CMode::Val, t, a, &mut out)?;
        match out.as_slice() {
            [Arg::Value(o)] => Ok(o.clone()),
            [Arg::Moved(p)] => Ok(Operand::Read(p.clone())),
            _ => Err(unsupported("an argument with no runtime value")),
        }
    }

    /// A `Ptr<T>` argument at a type parameter `T`, as a byte pointer
    /// (`Erase.ptrArg`). In a shared body a `Ptr<T>` is a value of a generic
    /// type like any other, so it lives behind the address of its bytes:
    /// this reads the pointer out.
    fn ptr_arg(&mut self, t: &Ty, a: &CArg) -> Result<Operand> {
        let target = Box::new(t.clone());
        self.handle_arg(&Ty::Ptr { target }, a)
    }

    /// [`Self::ptr_arg`] at the type `whole` of a pointer or a static's
    /// address.
    fn handle_arg(&mut self, whole: &Ty, a: &CArg) -> Result<Operand> {
        let src = match a {
            CArg::Val {
                o: c::Operand::Copy { p } | c::Operand::Move { p },
            } => match self.place(p)? {
                PlaceL::Dyn(l, _) => Some(l),
                _ => None,
            },
            _ => None,
        };
        let Some(l) = src else {
            return self.one_arg(whole, a);
        };
        let at = self.typed_pointer(l, byte_ptr());
        let v = self.temp(byte_ptr());
        self.emit(Stmt::Assign(
            Place::local(v),
            Value::Use(Operand::Read(Place::local(at).deref())),
        ));
        Ok(Operand::Read(Place::local(v)))
    }

    fn write_pointer(&mut self, dest: Option<Operand>, value: Value) -> Result<()> {
        // Ptr<T> itself is dynamic. Write its pointer bytes into
        // the caller's slot, just as a load writes its result.
        let Some(Operand::Read(Place {
            root: crate::ir::Root::Local(l),
            path,
        })) = dest
        else {
            return Err(unsupported("a pointer result without a local slot"));
        };
        if !path.is_empty() {
            return Err(unsupported("a projected pointer result slot"));
        }
        let slot = self.typed_pointer(l, byte_ptr());
        self.emit(Stmt::Assign(Place::local(slot).deref(), value));
        Ok(())
    }

    /// Loan of the data, excluding the descriptor. Never form an
    /// element address in an empty slice or one with no runtime bytes.
    pub(super) fn slice_storage(&mut self, path: Place, elem: Ty) -> Result<(LocalId, Operand)> {
        let out = self.temp(byte_ptr());
        let read = |l| Operand::Read(Place::local(l));
        let word = self.cx.usize_rty();
        let len = self.temp(word);
        self.emit(Stmt::Assign(
            Place::local(len),
            Value::Len(path.clone(), self.cx.target.pointer_width.bits()),
        ));
        let size = self.temp(word);
        let stride = self.witness(&elem)?.0;
        self.emit(Stmt::Assign(
            Place::local(size),
            Value::Prim(Op::Mul, Overflow::Proved, read(len), stride),
        ));
        // Asking for a zero-length range's address must preserve its
        // alignment without forming a reference to an absent element.
        self.emit(Stmt::Assign(Place::local(out), Value::SliceData(path)));
        Ok((out, read(size)))
    }

    /// The data address and the byte extent of a borrowed place.
    /// Descriptors describe the source. They are never part of its data.
    fn view_origin(&mut self, p: &c::Place, a: &Ty) -> Result<(LocalId, Operand)> {
        let path = self.place(p)?;
        let zero = self.cx.usize_const(0);
        let out = self.temp(byte_ptr());
        let read = |l| Operand::Read(Place::local(l));
        let size = match path {
            PlaceL::Erased(_) => {
                self.emit(Stmt::Assign(Place::local(out), Value::EmptyPtr));
                zero
            }
            PlaceL::Dyn(l, _) => {
                self.emit(Stmt::Assign(Place::local(out), Value::Use(read(l))));
                self.witness(a)?.0
            }
            PlaceL::Whole(path, _) => {
                if let Some(elem) = view_element(a) {
                    return self.slice_storage(path, elem);
                } else {
                    let addr = self.address_of(path, self.rty(a)?);
                    let bytes = self.type_id(byte_ptr());
                    self.emit(Stmt::Assign(
                        Place::local(out),
                        Value::PointerCast(Operand::Read(addr), bytes),
                    ));
                    self.witness(a)?.0
                }
            }
            _ => return Err(unsupported("a view of a split place")),
        };
        Ok((out, size))
    }

    /// Locate the descriptor inside any transparent wrappers. Only the
    /// descriptor itself is copied. Its address is never the data address.
    fn descriptor_path(&mut self, mut path: Place, mut t: Ty) -> Result<(Place, Ty)> {
        loop {
            if let Some(elem) = view_element(&t) {
                return Ok((path, elem));
            }
            let (name, u) = Concrete(self.cx)
                .payload(&t)
                .ok_or_else(|| unsupported("a non-transparent descriptor"))?;
            let PlaceL::Whole(next, _) = self.field(path, &t, &name)? else {
                return Err(unsupported("an erased descriptor"));
            };
            path = next;
            t = u;
        }
    }

    /// The outer count changes by the array length of a join or cut,
    /// even if each element occupies zero bytes.
    pub(super) fn hold_coerce(&mut self, x: &str, types: &[Ty], args: &[CArg]) -> Result<()> {
        let ([a, b], [CArg::Shr { p } | CArg::Mut { p }]) = (types, args) else {
            return Err(unsupported("invalid coerce"));
        };
        if !self.cx.descriptor(a)? {
            return self.hold_view(x, types, args);
        }
        let PlaceL::Whole(src, _) = self.place(p)? else {
            return Err(unsupported("a split descriptor"));
        };
        let (src, source_elem) = self.descriptor_path(src, a.clone())?;
        let desc = Place::local(self.temp(self.rty(b)?));
        let (dst, elem) = self.descriptor_path(desc.clone(), b.clone())?;
        let len = self.temp(self.cx.usize_rty());
        self.emit(Stmt::Assign(
            Place::local(len),
            Value::Len(src.clone(), self.cx.target.pointer_width.bits()),
        ));
        let change = Concrete(self.cx).change(source_elem, elem.clone())?;
        let (op, n) = change.ok_or_else(|| unsupported("incompatible structural part counts"))?;
        if n != 1 {
            self.emit(Stmt::Assign(
                Place::local(len),
                Value::Prim(
                    op,
                    Overflow::Proved,
                    Operand::Read(Place::local(len)),
                    self.cx.usize_const(n),
                ),
            ));
        }
        let addr = self.temp(byte_ptr());
        self.emit(Stmt::Assign(Place::local(addr), Value::SliceData(src)));
        let ptr = self.typed_pointer(addr, self.rty(&elem)?);
        self.emit(Stmt::Assign(
            dst,
            Value::Range(Place::local(ptr), Index::Literal(0), Index::Local(len)),
        ));
        self.names
            .insert(x.to_owned(), Bind::Place(desc, b.clone()));
        Ok(())
    }

    /// A view is another path to the same place. In particular there is
    /// no copy to write back at release, even for a nested mutable view.
    pub(super) fn hold_view(&mut self, x: &str, types: &[Ty], args: &[CArg]) -> Result<()> {
        let ([a, b], [CArg::Shr { p } | CArg::Mut { p }]) = (types, args) else {
            return Err(unsupported("invalid view"));
        };
        let (addr, bytes) = self.view_origin(p, a)?;
        let binding = if let Some(elem) = view_element(b) {
            let ptr = self.typed_pointer(addr, self.rty(&elem)?);
            let n = self.temp(self.cx.usize_rty());
            let stride = self.witness(&elem)?.0;
            self.emit(Stmt::Assign(
                Place::local(n),
                Value::Prim(Op::Div, Overflow::Proved, bytes, stride),
            ));
            let desc = Place::local(self.temp(self.rty(b)?));
            self.emit(Stmt::Assign(
                desc.clone(),
                Value::Range(Place::local(ptr), Index::Literal(0), Index::Local(n)),
            ));
            Bind::Place(desc, b.clone())
        } else if mentions_param(b) {
            Bind::Dyn(addr, b.clone())
        } else {
            let rt = self.rty(b)?;
            if rt.is_runtime() {
                let ptr = self.typed_pointer(addr, rt);
                Bind::Place(Place::local(ptr).then(Proj::Deref), b.clone())
            } else {
                Bind::Erased(b.clone())
            }
        };
        self.names.insert(x.to_owned(), binding);
        Ok(())
    }

    /// Copy or zero the representation directly in the output storage. A shared
    /// function can receive either address from its caller. When given
    /// a slice, use the first byte, never the descriptor or a typed load.
    pub(super) fn representation(
        &mut self,
        types: &[Ty],
        args: &[CArg],
        dest: Option<Operand>,
    ) -> Result<Value> {
        let Some(b) = types.last() else {
            return Err(unsupported("a representation without its target"));
        };
        let slice;
        let source = match (types, args) {
            ([_], []) => None,
            ([a, _], [src] | [src, _]) => Some((a, src)),
            ([_], [src @ CArg::Shr { .. }]) => {
                slice = Ty::Slice {
                    elem: Box::new(Ty::Int {
                        width: 8,
                        signed: false,
                        size: false,
                    }),
                };
                Some((&slice, src))
            }
            _ => return Err(unsupported("invalid transmute")),
        };
        let (bytes, _) = self.witness(b)?;
        let direct = dest.is_none();
        let (dst, result) = if let Some(d) = dest {
            (d, Value::Use(Operand::Unit))
        } else {
            let rt = self.rty(b)?;
            if !rt.is_runtime() {
                return Ok(Value::Use(Operand::Unit));
            }
            let tmp = self.temp(rt);
            let ptr = self.address_of(Place::local(tmp), rt);
            (
                self.byte_address(ptr),
                Value::Use(Operand::Read(Place::local(tmp))),
            )
        };
        let Some((a, src)) = source else {
            let zero = Operand::Integer {
                bits: 8,
                signed: false,
                value: crate::IntegerValue::Unsigned(0),
            };
            self.emit(Stmt::SetBytes(dst, zero, bytes));
            return Ok(result);
        };
        let p = match src {
            CArg::Shr { p }
            | CArg::Val {
                o: c::Operand::Move { p } | c::Operand::Copy { p },
            } => p,
            CArg::Val { .. } => {
                // Spill a constant only when there is no addressable place.
                let rt = self.rty(a)?;
                if rt.is_runtime() {
                    let tmp = self.temp(rt);
                    let value = self.one_arg(a, src)?;
                    self.emit(Stmt::Assign(Place::local(tmp), Value::Use(value)));
                    let addr = self.address_of(Place::local(tmp), rt);
                    let ptr = self.byte_address(addr);
                    self.emit(Stmt::CopyBytes(dst, ptr, bytes));
                }
                return Ok(result);
            }
            _ => return Err(unsupported("invalid transmute source")),
        };
        if let [_, CArg::Val { o }] = args {
            let base = match self.place(p)? {
                PlaceL::Dyn(l, _) => Operand::Read(Place::local(l)),
                PlaceL::Whole(path, _) => {
                    let t = self.rty(a)?;
                    self.word_storage(path, t)
                }
                PlaceL::Erased(_) => return Ok(result),
                _ => return Err(unsupported("a split union")),
            };
            let i = self
                .operand(o)?
                .ok_or_else(|| unsupported("missing union offset"))?;
            let from = self.temp(byte_ptr());
            let address = Stmt::Assign(Place::local(from), Value::Offset(base, i));
            let src = Operand::Read(Place::local(from));
            if matches!(
                b,
                Ty::Int {
                    size: true,
                    signed: false,
                    ..
                }
            ) {
                // Copy a possibly unaligned address into pointer storage
                // before extracting the number. Never rebuild a pointer.
                let tmp = self.temp(byte_ptr());
                self.emit(address);
                let slot = self.word_storage(Place::local(tmp), byte_ptr());
                self.emit(Stmt::CopyBytes(slot, src, bytes.clone()));
                let address = Value::PointerAddress(Operand::Read(Place::local(tmp)));
                if direct {
                    return Ok(address);
                }
                let rt = self.cx.usize_rty();
                let n = self.temp(rt);
                self.emit(Stmt::Assign(Place::local(n), address));
                let value = self.word_storage(Place::local(n), rt);
                self.emit(Stmt::CopyBytes(dst, value, bytes));
            } else {
                // For a zero-width result even forming the address could
                // go outside the allocation. Guard the offset as well.
                let empty = self.temp(RTy::bool());
                self.emit(Stmt::Assign(
                    Place::local(empty),
                    Value::Prim(
                        Op::Eq,
                        Overflow::Checked,
                        bytes.clone(),
                        self.cx.usize_const(0),
                    ),
                ));
                let start = self.emit(address);
                let copy = self.emit(Stmt::CopyBytes(dst, src, bytes));
                self.branch_arms.extend([start.0, copy.0]);
                self.branch(
                    Operand::Read(Place::local(empty)),
                    Stmt::Block(vec![]),
                    Stmt::Block(vec![start, copy]),
                );
            }
            return Ok(result);
        }
        match self.place(p)? {
            PlaceL::Dyn(l, _) => {
                self.emit(Stmt::CopyBytes(dst, Operand::Read(Place::local(l)), bytes));
            }
            PlaceL::Erased(_) => (),
            PlaceL::Whole(path, _) if matches!(a, Ty::Slice { elem } if matches!(**elem, Ty::Int { width: 8, signed: false, size: false })) =>
            {
                // Empty slices need no first element, even for taking its address.
                let empty = self.temp(RTy::bool());
                self.emit(Stmt::Assign(
                    Place::local(empty),
                    Value::Prim(
                        Op::Eq,
                        Overflow::Checked,
                        bytes.clone(),
                        self.cx.usize_const(0),
                    ),
                ));
                let ptr = self.temp(byte_ptr());
                let first = path.then(Proj::Element(Index::Literal(0)));
                let address = self.emit(Stmt::Assign(Place::local(ptr), Value::Address(first)));
                let copy = self.emit(Stmt::CopyBytes(
                    dst,
                    Operand::Read(Place::local(ptr)),
                    bytes,
                ));
                self.branch_arms.extend([address.0, copy.0]);
                self.branch(
                    Operand::Read(Place::local(empty)),
                    Stmt::Block(vec![]),
                    Stmt::Block(vec![address, copy]),
                );
            }
            PlaceL::Whole(path, _) => {
                let rt = self.rty(a)?;
                let ptr = self.address_of(path, rt);
                let src = self.byte_address(ptr);
                self.emit(Stmt::CopyBytes(dst, src, bytes));
            }
            _ => return Err(unsupported("transmute of a split place")),
        }
        Ok(result)
    }

    fn tag_word(&mut self, op: c::MemOp, ptr: Operand, word: Operand) -> Value {
        match op {
            c::MemOp::TagSet => Value::PointerTag(ptr, word),
            c::MemOp::TagClear => Value::PointerClear(ptr, word),
            _ => {
                let address = self.temp(self.cx.usize_rty());
                self.emit(Stmt::Assign(
                    Place::local(address),
                    Value::PointerAddress(ptr),
                ));
                Value::Prim(
                    Op::BitAnd,
                    Overflow::Checked,
                    Operand::Read(Place::local(address)),
                    word,
                )
            }
        }
    }

    fn word_storage(&mut self, place: Place, rt: RTy) -> Operand {
        let address = self.address_of(place, rt);
        self.byte_address(address)
    }

    /// Nullable pointers and Tagged both occupy one word. Copy the
    /// representation at the boundary, without projecting a variant or
    /// reading a pointer through a place of the wrong type.
    pub(super) fn tag_static(
        &mut self,
        op: c::MemOp,
        ins: &[Ty],
        ret: &FnResult,
        os: &[Operand],
    ) -> Result<Value> {
        let ([src, _], FnResult::Owned { ty }, [p, n]) = (ins, ret, os) else {
            return Err(unsupported("invalid pointer tag"));
        };
        let src = self.rty(src)?;
        let input = Place::local(self.temp(src));
        self.emit(Stmt::Assign(input.clone(), Value::Use(p.clone())));
        let tmp = Place::local(self.temp(byte_ptr()));
        let raw = self.word_storage(tmp.clone(), byte_ptr());
        let from = self.word_storage(input, src);
        let width = Operand::SizeOf(self.type_id(byte_ptr()));
        self.emit(Stmt::CopyBytes(raw.clone(), from, width.clone()));
        let value = self.tag_word(op, Operand::Read(tmp.clone()), n.clone());
        if op == c::MemOp::TagBits {
            return Ok(value);
        }
        self.emit(Stmt::Assign(tmp, value));
        let rt = self.rty(ty)?;
        let out = Place::local(self.temp(rt));
        let to = self.word_storage(out.clone(), rt);
        self.emit(Stmt::CopyBytes(to, raw, width));
        Ok(Value::Use(Operand::Read(out)))
    }

    /// A memory operation (RFC 0082 `mach.model`) at a type parameter `T` in
    /// a shared body (`Erase.memDyn`): byte copies of `T`'s size from its
    /// record. A loaded value goes to the dynamic place `dest`; a stored one
    /// comes from its dynamic place.
    fn mem_dyn(
        &mut self,
        op: c::MemOp,
        types: &[Ty],
        ret: &FnResult,
        args: &[CArg],
        dest: Option<Operand>,
    ) -> Result<Value> {
        use c::MemOp::{StaticMark, StaticStorage, StaticUnmark};
        if op == c::MemOp::SliceBound {
            return Ok(Value::Use(Operand::Unit));
        }
        if matches!(op, StaticMark | StaticStorage | StaticUnmark) {
            let Some(CArg::Shr { p }) = args.first() else {
                return Err(unsupported("a step on a static mut without its place"));
            };
            let PlaceL::Dyn(l, t) = self.place(p)? else {
                return Err(unsupported("a step on a static mut of a known type"));
            };
            let fields = self.cx.struct_fields(&t)?;
            let [_, (storage, _), (mark, _)] = fields.as_slice() else {
                return Err(unsupported("an invalid static mut"));
            };
            if op == StaticStorage {
                let PlaceL::Dyn(s, slot) = self.dyn_field(l, &t, storage)? else {
                    return Err(unsupported("a static mut without its storage"));
                };
                let PlaceL::Dyn(at, _) = self.dyn_payload_field(s, &slot, 1, 0)? else {
                    return Err(unsupported("a static mut without its storage"));
                };
                self.write_pointer(dest, Value::Use(Operand::Read(Place::local(at))))?;
                return Ok(Value::Use(Operand::Unit));
            }
            let PlaceL::Whole(mark, _) = self.dyn_field(l, &t, mark)? else {
                return Err(unsupported("a static mut without its mark"));
            };
            return self.mark_static(op, mark.then(FULL), ret);
        }
        if op == c::MemOp::CellAt {
            let Some(CArg::Shr { p }) = args.first() else {
                return Err(unsupported("a cell's address without its place"));
            };
            let PlaceL::Dyn(l, _) = self.place(p)? else {
                return Err(unsupported("a cell of a known type"));
            };
            self.write_pointer(dest, Value::Use(Operand::Read(Place::local(l))))?;
            return Ok(Value::Use(Operand::Unit));
        }
        if matches!(
            op,
            c::MemOp::Common | c::MemOp::Transmute | c::MemOp::Coerce | c::MemOp::Zeroed
        ) {
            return self.representation(types, args, dest);
        }
        if matches!(
            op,
            c::MemOp::TagSet | c::MemOp::TagClear | c::MemOp::TagBits
        ) {
            let ([t, _], [p, CArg::Val { o }]) = (types, args) else {
                return Err(unsupported("invalid pointer tag"));
            };
            let ptr = self.ptr_arg(t, p)?;
            let word = self
                .operand(o)?
                .ok_or_else(|| unsupported("missing tag or mask"))?;
            let value = self.tag_word(op, ptr, word);
            if op == c::MemOp::TagBits {
                return Ok(value);
            }
            self.write_pointer(dest, value)?;
            return Ok(Value::Use(Operand::Unit));
        }
        if op == c::MemOp::PtrAddress {
            let ([t], [p]) = (types, args) else {
                return Err(unsupported("invalid pointer address"));
            };
            return Ok(Value::PointerAddress(self.ptr_arg(t, p)?));
        }
        if op == c::MemOp::PtrCast {
            let ([t, u], [p]) = (types, args) else {
                return Err(unsupported("invalid pointer cast"));
            };
            let src = self.ptr_arg(t, p)?;
            let rt = abi_rty(
                self.cx,
                &Ty::Ptr {
                    target: Box::new(u.clone()),
                },
            )?;
            let value = Value::PointerCast(src, self.type_id(rt));
            if !mentions_param(u) {
                return Ok(value);
            }
            self.write_pointer(dest, value)?;
            return Ok(Value::Use(Operand::Unit));
        }
        let [t] = types else {
            return Err(unsupported("a memory operation without its type"));
        };
        if op == c::MemOp::ViewStride {
            return Ok(Value::Use(match t {
                Ty::Slice { elem } => self.witness(elem)?.0,
                _ => self.cx.usize_const(1),
            }));
        }
        let elem = if op == c::MemOp::AlignOf {
            view_element(t)
        } else {
            None
        };
        let (size, align) = self.witness(elem.as_ref().unwrap_or(t))?;
        // A layout query's result is a concrete `usize`, read from the record.
        if matches!(op, c::MemOp::SizeOf | c::MemOp::AlignOf) {
            if dest.is_some() {
                return Err(unsupported("a layout query into a generic place"));
            }
            return Ok(Value::Use(if op == c::MemOp::SizeOf {
                size
            } else {
                align
            }));
        }
        let usize = Ty::Int {
            width: self.cx.target.pointer_width.bits(),
            signed: false,
            size: true,
        };
        let u8t = Ty::Int {
            width: 8,
            signed: false,
            size: false,
        };
        let bytes = |this: &mut Self, n: &CArg| -> Result<Operand> {
            let b = this.temp(this.cx.usize_rty());
            let n = this.one_arg(&usize, n)?;
            this.emit(Stmt::Assign(
                Place::local(b),
                Value::Prim(Op::Mul, Overflow::Wrapping, n, size.clone()),
            ));
            Ok(Operand::Read(Place::local(b)))
        };
        use c::MemOp as M;
        match (op, args) {
            // Shared calls still carry the Core argument list. For these
            // three operations Core checks every trailing argument is a
            // by-value Phantom holding. Only the pointer and (for a store)
            // the value have runtime operands.
            (M::Load | M::Take, [p, ..]) => {
                let Some(d) = dest else {
                    return Err(unsupported("a generic result with nowhere to go"));
                };
                let p = self.ptr_arg(t, p)?;
                self.emit(Stmt::CopyBytes(d, p, size));
            }
            (M::Store, [p, CArg::Val { o: v }, ..]) => {
                let src = self.dyn_source(v)?;
                let p = self.ptr_arg(t, p)?;
                self.emit(Stmt::CopyBytes(p, Operand::Read(Place::local(src)), size));
            }
            // a cell has the bytes of its content
            (M::CellNew | M::CellInto, [CArg::Val { o }]) => {
                let Some(d) = dest else {
                    return Err(unsupported("a generic result with nowhere to go"));
                };
                let src = self.dyn_source(o)?;
                self.emit(Stmt::CopyBytes(d, Operand::Read(Place::local(src)), size));
            }
            (M::Offset, [p, _, i]) => {
                let base = self.ptr_arg(t, p)?;
                let n = bytes(self, i)?;
                self.write_pointer(dest, Value::Offset(base, n))?;
            }
            (M::Copy, [s, d, n]) => {
                let d = self.ptr_arg(t, d)?;
                let s = self.ptr_arg(t, s)?;
                let n = bytes(self, n)?;
                self.emit(Stmt::CopyBytes(d, s, n));
            }
            (M::Move, [s, d, n]) => {
                let d = self.ptr_arg(t, d)?;
                let s = self.ptr_arg(t, s)?;
                let n = bytes(self, n)?;
                self.emit(Stmt::MoveBytes(d, s, n));
            }
            (M::WriteBytes, [d, b, n]) => {
                let d = self.ptr_arg(t, d)?;
                let b = self.one_arg(&u8t, b)?;
                let n = bytes(self, n)?;
                self.emit(Stmt::SetBytes(d, b, n));
            }
            _ => return Err(unsupported("a memory operation with the wrong operands")),
        }
        Ok(Value::Use(Operand::Unit))
    }

    /// Write operand `o` of type `t` at `at` bytes past the address in `l`.
    fn write_part(&mut self, l: LocalId, at: Operand, t: &Ty, o: &c::Operand) -> Result<()> {
        if self.is_dyn(t) {
            let src = self.dyn_source(o)?;
            let dst = self.offset(l, at, RTy::int(8, false));
            let (size, _) = self.witness(t)?;
            self.emit(Stmt::CopyBytes(
                Operand::Read(Place::local(dst)),
                Operand::Read(Place::local(src)),
                size,
            ));
        } else if let Some(v) = self.operand(o)? {
            let rt = self.rty(t)?;
            let dst = self.offset(l, at, rt);
            self.emit(Stmt::Assign(Place::local(dst).deref(), Value::Use(v)));
        }
        Ok(())
    }

    /// `p := r` where `p` is dynamic, its address in `l`.
    pub(super) fn assign_dyn(
        &mut self,
        l: LocalId,
        t: &Ty,
        r: &c::RVal,
        start: usize,
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        match r {
            // a transport moves the same bytes (`logic.transport`)
            c::RVal::Use { o } | c::RVal::Transport { o, .. } => {
                let src = self.dyn_source(o)?;
                let (size, _) = self.witness(t)?;
                self.emit(Stmt::CopyBytes(
                    Operand::Read(Place::local(l)),
                    Operand::Read(Place::local(src)),
                    size,
                ));
            }
            c::RVal::Struct { fields, .. } => {
                let decl = self.cx.struct_fields(t)?;
                let layout = self.layout(t)?;
                for (i, (name, ft)) in decl.iter().enumerate() {
                    let Some(at) = layout.fields[i].clone() else {
                        continue;
                    };
                    let o = c::kernel::lookup(fields, name.as_str())
                        .ok_or_else(|| unsupported("a struct value missing a runtime field"))?;
                    self.write_part(l, at, ft, o)?;
                }
            }
            c::RVal::Variant { v, fields, .. } => {
                let variants = self.cx.enum_variants(t)?;
                let vi = variants
                    .iter()
                    .position(|(n, _)| n == v)
                    .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
                let layout = self.layout(t)?;
                self.write_tag(l, &layout, vi);
                // the operands are the run-time components' (`core.syntax.rvalues`)
                let runtime = (variants[vi].1.iter().enumerate()).filter(|(_, t)| !t.is_logical());
                for ((j, ft), o) in runtime.zip(fields) {
                    if let Some(at) = layout.variants[vi][j].clone() {
                        self.write_part(l, at, ft, o)?;
                    }
                }
            }
            c::RVal::Array { elems, .. } => {
                let Ty::Array { elem, .. } = t else {
                    return Err(unsupported("an array value of another type"));
                };
                let (stride, _) = self.witness(elem)?;
                let mut at = self.cx.usize_const(0);
                for o in elems {
                    self.write_part(l, at.clone(), elem, o)?;
                    at = self.add(at, stride.clone());
                }
            }
            c::RVal::Tuple { elems, .. } => {
                let Ty::Tuple { elems: ts, .. } = t else {
                    return Err(unsupported("a tuple value of another type"));
                };
                let layout = self.layout(t)?;
                let runtime = ts.iter().enumerate().filter(|(_, t)| !t.is_logical());
                for ((i, et), o) in runtime.zip(elems) {
                    if let Some(at) = layout.fields[i].clone() {
                        self.write_part(l, at, et, o)?;
                    }
                }
            }
            // an erased function's result has no bytes to write
            // (`fn.erase`, `erase.phantom`)
            c::RVal::Call { f, .. } if matches!(&f.callee, Callee::Fn { g } if self.cx.signature(g).is_none()) =>
                {}
            c::RVal::Call { f, args, .. } => {
                let dest = Operand::Read(Place::local(l));
                let Some(v) = self.call_shared(f, args, Some(dest))? else {
                    return Err(unsupported(
                        "a call with a generic result at a concrete type",
                    ));
                };
                let unit = self.temp(RTy::unit());
                self.emit(Stmt::Assign(Place::local(unit), v));
            }
            // `core.check.replace`: `o` first, then the old bytes out and
            // `o`'s in.
            c::RVal::Replace { p, o } => {
                let src = self.dyn_source(o)?;
                let PlaceL::Dyn(at, _) = self.place(p)? else {
                    return Err(unsupported("replacing a place of another type"));
                };
                let (size, _) = self.witness(t)?;
                self.emit(Stmt::CopyBytes(
                    Operand::Read(Place::local(l)),
                    Operand::Read(Place::local(at)),
                    size.clone(),
                ));
                self.emit(Stmt::CopyBytes(
                    Operand::Read(Place::local(at)),
                    Operand::Read(Place::local(src)),
                    size,
                ));
            }
            _ => return Err(unsupported("this value of a generic type in a shared body")),
        }
        self.flush(start, out);
        Ok(())
    }

    /// An argument for a parameter of the shared ABI.
    fn shared_arg(&mut self, mode: CMode, t: &Ty, a: &CArg, out: &mut Vec<Arg>) -> Result<()> {
        if !mentions_param(t) {
            return self.arg(mode, t, a, out);
        }
        let l = match a {
            CArg::Val { o } => self.dyn_source(o)?,
            CArg::Shr { p } | CArg::Mut { p } => match self.place(p)? {
                PlaceL::Dyn(l, _) => l,
                _ => return Err(unsupported("lending a place of a generic type")),
            },
            _ => return Err(unsupported("a tuple of places of a generic type")),
        };
        out.push(Arg::Value(Operand::Read(Place::local(l))));
        Ok(())
    }

    /// An argument for a parameter declared at type `decl` and closed at
    /// `t`, of the shared ABI: as [`Fx::arg`] where `decl` is concrete; by
    /// address where it is generic, a concrete argument spilled to a
    /// temporary first when passed by value.
    ///
    /// A lent tuple is one place per component, and the shared body takes
    /// the address of one tuple. Each is copied into a tuple of its own and,
    /// where lent `&mut`, copied back after the call.
    fn declared_arg(
        &mut self,
        mode: CMode,
        decl: &Ty,
        t: &Ty,
        a: &CArg,
        out: &mut SharedArgs,
    ) -> Result<()> {
        if !mentions_param(decl) {
            return self.arg(mode, t, a, &mut out.args);
        }
        if self.is_dyn(t) {
            return self.shared_arg(mode, t, a, &mut out.args);
        }
        let rt = self.rty(t)?;
        if !rt.is_runtime() {
            let b = self.no_bytes();
            out.push(b);
            return Ok(());
        }
        let place = match a {
            CArg::Val { o } => {
                let v = self
                    .operand(o)?
                    .ok_or_else(|| unsupported("a value of a generic type with no content"))?;
                let tmp = self.temp(rt);
                self.emit(Stmt::Assign(Place::local(tmp), Value::Use(v)));
                Place::local(tmp)
            }
            CArg::Shr { p } | CArg::Mut { p } => match self.place(p)? {
                PlaceL::Whole(q, _) => q,
                _ if super::partless(t) => {
                    let b = self.no_bytes();
                    out.push(b);
                    return Ok(());
                }
                apart => {
                    let parts = self.parts(apart)?;
                    self.gather(mode, &parts, t, out)?
                }
            },
            CArg::Shrs { ps } | CArg::Muts { ps, .. } => {
                let parts = self.lent(ps)?;
                self.gather(mode, &parts, t, out)?
            }
            CArg::Group { ps, shape, proofs } => {
                let leaves = self.lent(ps)?;
                let whole = c::group_places(shape, proofs, leaves.into_iter());
                let Some(Bind::Group(parts, _)) = whole.map(grouped) else {
                    return Err(unsupported("a tuple of places of another shape"));
                };
                self.gather(mode, &parts, t, out)?
            }
        };
        let ptr = self.address_of(place, rt);
        let b = self.byte_address(ptr);
        out.push(b);
        Ok(())
    }

    /// The places of a lent tuple, or of a nested one its leaves.
    fn lent(&mut self, ps: &[c::Place]) -> Result<Vec<Bind>> {
        let mut parts = vec![];
        for p in ps {
            let place = self.place(p)?;
            parts.push(self.part(place)?);
        }
        Ok(parts)
    }

    /// The parts of a tuple of places that lie apart.
    fn parts(&self, place: PlaceL) -> Result<Vec<Bind>> {
        match place {
            PlaceL::Group(parts, _) => Ok(parts),
            PlaceL::Split(parts, Ty::Tuple { elems, .. }) => {
                let parts = parts.into_iter().zip(elems);
                Ok(parts
                    .map(|(part, t)| match part {
                        Some(p) => Bind::Place(p, t),
                        None => Bind::Erased(t),
                    })
                    .collect())
            }
            _ => Err(unsupported("lending a place that is not whole")),
        }
    }

    /// A lent place of a concrete type, as a part of a tuple of places.
    fn part(&self, place: PlaceL) -> Result<Bind> {
        Ok(match place {
            PlaceL::Whole(_, t) if !self.rty(&t)?.is_runtime() => Bind::Erased(t),
            PlaceL::Whole(p, t) => Bind::Place(p, t),
            PlaceL::Erased(t) => Bind::Erased(t),
            PlaceL::Group(_, ref t) | PlaceL::Split(_, ref t) => {
                let t = t.clone();
                Bind::Group(self.parts(place)?, t)
            }
            _ => return Err(unsupported("a non-concrete leaf of a borrowed tuple")),
        })
    }

    /// One tuple of type `t` with the values of `parts`.
    fn gather(
        &mut self,
        mode: CMode,
        parts: &[Bind],
        t: &Ty,
        out: &mut SharedArgs,
    ) -> Result<Place> {
        let whole = match self.read_group(parts, t)? {
            Some(Operand::Read(whole)) => whole,
            Some(unit) => {
                let whole = Place::local(self.temp(RTy::unit()));
                self.emit(Stmt::Assign(whole.clone(), Value::Use(unit)));
                whole
            }
            None => return Err(unsupported("a borrowed tuple without storage")),
        };
        if mode == CMode::Mut {
            out.put_back.extend(group_leaves(parts, &whole));
        }
        Ok(whole)
    }

    /// Copy back what a call wrote to the tuples made for it.
    fn put_back(&mut self, parts: Vec<(Place, Place)>) {
        for (part, field) in parts {
            self.emit(Stmt::Assign(part, Value::Use(Operand::Read(field))));
        }
    }

    /// Build the table for a call at an opened witness. Its concrete type
    /// is unknown even after specialization. The entry ABI is the static
    /// table ABI, but the argument blocks live only for this call.
    fn local_table(&mut self, b: &c::Bound, u: &Ty, e: &c::Ev) -> Result<LocalId> {
        let c::Ev::Impl {
            name, types, reqs, ..
        } = e
        else {
            return Err(unsupported("a bound the caller does not have"));
        };
        let cx = self.cx;
        let family = b.r#trait;
        let imp = cx
            .impl_named(name)
            .ok_or_else(|| unsupported("a table without its implementation"))?;
        let decl = trait_decl(cx, &family)?;
        let rt = RTy::table(&family);
        let table = self.temp(rt);
        let addr = self.temp(RTy::ptr(rt));
        self.emit(Stmt::Assign(
            Place::local(addr),
            Value::Address(Place::local(table)),
        ));
        let mut at = 0;
        let mut push = |fx: &mut Self, word: Operand| {
            fx.emit(Stmt::Assign(
                Place::local(table).field(at),
                Value::Use(word),
            ));
            at += 1;
        };
        let mut used = [false; 2];
        for (member, _) in runtime_members(cx, &family)? {
            let common = data::common(cx, &family, member, e, true).ok_or_else(|| {
                unsupported("a member that needs the concrete type of an opened witness")
            })?;
            let function = common.function;
            used[common.given as usize] = true;
            let key = InstanceKey::Entry {
                r#trait: family,
                member: *member,
                function,
            };
            let id = self.callee_id(&function, vec![], vec![], key);
            push(self, Operand::Function(id));
        }
        for a in &decl.assocs {
            let ty = data::assoc_at(cx, b, u, std::slice::from_ref(e), a);
            let record = self.record(&ty)?;
            let rp = self.temp(RTy::ptr(RTy::record(0)));
            let pid = self.type_id(RTy::ptr(RTy::record(0)));
            self.emit(Stmt::Assign(
                Place::local(rp),
                Value::PointerCast(record, pid),
            ));
            for i in 0..RECORD {
                push(self, Operand::Read(Place::local(rp).deref().field(i)));
            }
        }
        for given in data::Given::ALL {
            let mut words = vec![];
            if used[given as usize] {
                let lead;
                let receiver;
                let (ps, ts, es) = match given {
                    data::Given::Implementation => (
                        &imp.type_params[..],
                        &types[..imp.type_params.len()],
                        &reqs[..],
                    ),
                    data::Given::Receiver => {
                        lead = c::kernel::lead_at(decl, vec![]);
                        receiver = std::iter::once(u.clone())
                            .chain(b.args.iter().cloned())
                            .collect::<Vec<_>>();
                        (&lead[..], &receiver[..], std::slice::from_ref(e))
                    }
                };
                let subst = bind(ps, ts)?;
                let evs = c::kernel::evidence_for(ps, es);
                for t in ts {
                    words.push(self.record(t)?);
                }
                for (p, t) in ps.iter().zip(ts) {
                    let mine =
                        c::kernel::lookup(&evs, p.name.as_str()).map_or(&[][..], Vec::as_slice);
                    for goal in bound_refs(cx, p) {
                        let ev = cx.brought_ev(p, mine, &goal);
                        let goal = bound_at(cx, &goal, ps, &subst, &evs, &self.scope);
                        let arg = if given == data::Given::Receiver
                            && goal.r#trait == family
                            && goal.args == b.args
                            && t == u
                        {
                            Operand::Read(Place::local(addr))
                        } else {
                            self.table_of(&goal, t, ev)?
                        };
                        words.push(self.byte_cast(arg));
                    }
                }
            }
            let word = if words.is_empty() {
                self.no_bytes()
            } else {
                let block = RTy::array(byte_ptr(), words.len() as u64);
                let tmp = self.temp(block);
                for (i, word) in words.into_iter().enumerate() {
                    self.emit(Stmt::Assign(
                        Place::local(tmp).element(Index::Literal(i as _)),
                        Value::Use(word),
                    ));
                }
                let p = self.address_of(Place::local(tmp), block);
                self.byte_address(p)
            };
            push(self, word);
        }
        if !decl.assoc_bounds.is_empty() {
            let (_, si, ei) = cx.named_impl(e).ok_or_else(|| {
                unsupported("an associated bound without implementation evidence")
            })?;
            let sigma = std::iter::once(c::Name::new("Self"))
                .chain(decl.params.iter().copied())
                .zip(std::iter::once(u.clone()).chain(b.args.iter().cloned()))
                .collect();
            for (i, (a, goal)) in decl.assoc_bounds.iter().enumerate() {
                let k = decl.assoc_bounds[..i]
                    .iter()
                    .filter(|(n, _)| n == a)
                    .count();
                let ev = c::kernel::lookup(&imp.assoc_evidence, a.as_str())
                    .and_then(|es| es.get(k))
                    .and_then(|e| cx.subst_ev(&si, &ei, &imp.type_params, e))
                    .ok_or_else(|| unsupported("missing evidence for an associated bound"))?;
                let t = data::assoc_at(cx, b, u, std::slice::from_ref(e), a);
                let goal = bound_at(cx, goal, &[], &sigma, &vec![], &self.scope);
                // Follow one link, as in the static table linker. A
                // recursive projection can refer to this very table.
                let table = if t == *u && goal.r#trait == family && goal.args == b.args {
                    Operand::Read(Place::local(addr))
                } else if let Ty::Param { name } = &t {
                    let l = self
                        .bound_table(name, &goal.r#trait, &goal.args)
                        .ok_or_else(|| {
                            unsupported("a nested associated table for an opened witness")
                        })?;
                    Operand::Read(Place::local(l))
                } else {
                    self.table_of(&goal, &t, Some(ev))?
                };
                let word = self.byte_cast(table);
                push(self, word);
            }
        }
        Ok(addr)
    }

    /// The member table of `trait` at `u` for a call: a type parameter's
    /// from its bound; a concrete type's static.
    fn table_of(&mut self, b: &c::Bound, u: &Ty, e: Option<c::Ev>) -> Result<Operand> {
        match u {
            Ty::Param { name } => {
                let table = match self.bound_table(name, &b.r#trait, &b.args) {
                    Some(l) => l,
                    None => self.local_table(
                        b,
                        u,
                        e.as_ref()
                            .ok_or_else(|| unsupported("a bound the caller does not have"))?,
                    )?,
                };
                Ok(Operand::Read(Place::local(table)))
            }
            _ if !mentions_param(u) && !b.args.iter().any(mentions_param) => {
                Ok(self.table_address(b, u, e))
            }
            _ => Err(unsupported(
                "a bound at a type argument that is not a parameter",
            )),
        }
    }

    /// The value of a call of the shared ABI made by `call` from `args`,
    /// for a callee whose result is declared `decl` and closed at `ret`:
    /// where `decl` is generic, the result is written through an address
    /// passed last, `dest` when the result is dynamic, else a temporary's.
    fn shared_result(
        &mut self,
        decl: &FnResult,
        ret: &FnResult,
        dest: Option<Operand>,
        args: SharedArgs,
        call: impl FnOnce(Vec<Arg>) -> Value,
    ) -> Result<Value> {
        let SharedArgs { mut args, put_back } = args;
        let (FnResult::Owned { ty: decl }, FnResult::Owned { ty }) = (decl, ret) else {
            return Err(unsupported("a value of a call that yields places"));
        };
        // Where the call's own result goes, and the value of the call.
        let (r, value) = if !mentions_param(decl) {
            if put_back.is_empty() {
                return Ok(call(args));
            }
            let r = self.temp(result_rty(self.cx, ret)?);
            (r, Operand::Read(Place::local(r)))
        } else if self.is_dyn(ty) {
            let dest = dest.ok_or_else(|| unsupported("a generic result with nowhere to go"))?;
            args.push(Arg::Value(dest));
            if put_back.is_empty() {
                return Ok(call(args));
            }
            (self.temp(RTy::unit()), Operand::Unit)
        } else if self.rty(ty)?.is_runtime() {
            // A concrete result written through its address.
            let rt = self.rty(ty)?;
            let r = self.temp(rt);
            let ptr = self.address_of(Place::local(r), rt);
            let a = self.byte_address(ptr);
            args.push(Arg::Value(a));
            let value = Operand::Read(Place::local(r));
            (self.temp(RTy::unit()), value)
        } else {
            let nowhere = self.no_bytes();
            args.push(Arg::Value(nowhere));
            (self.temp(RTy::unit()), Operand::Unit)
        };
        self.emit(Stmt::Assign(Place::local(r), call(args)));
        self.put_back(put_back);
        Ok(Value::Use(value))
    }

    /// A call that the shared ABI carries: at dynamic type arguments, or of
    /// a member through a bound. Nothing for any other call. `dest` is where
    /// a dynamic result goes.
    pub(super) fn call_shared(
        &mut self,
        f: &c::Target,
        args: &[CArg],
        dest: Option<Operand>,
    ) -> Result<Option<Value>> {
        if self.shared.is_none() && self.opened.is_empty() {
            return Ok(None);
        }
        let types: Vec<Ty> = f.types.iter().map(|t| self.close(t)).collect();
        match &f.callee {
            Callee::Member {
                r#trait,
                args: targs,
                m,
                ..
            } => {
                let targs: Vec<Ty> = targs.iter().map(|t| self.close(t)).collect();
                if let [t @ Ty::Param { name }] = targs.as_slice()
                    && drop_bound(self.cx, r#trait).is_some()
                    && self.shared_discard(name, r#trait)
                    && let [CArg::Val { o }, ..] = args
                {
                    let l = self.dyn_source(o)?;
                    let dropped = self.drop_dyn(l, t)?;
                    let ret = FnResult::Owned {
                        ty: Ty::tuple(vec![Ty::unit(), Ty::unit()]),
                    };
                    return self.drop_result(dropped, &ret).map(Some);
                }
                let table = match targs.first() {
                    Some(t @ Ty::Param { name }) => {
                        if let Some(table) = self.bound_table(name, r#trait, &targs[1..]) {
                            table
                        } else {
                            let e = f.evidence.first().ok_or_else(|| {
                                unsupported("a member call through a bound not declared")
                            })?;
                            let mut b = c::Bound::new(r#trait.as_str());
                            b.args = targs[1..].into();
                            self.local_table(&b, t, &self.close_evidence(e))?
                        }
                    }
                    Some(Ty::Assoc {
                        r#trait: family,
                        args: parents,
                        name,
                        ..
                    }) if matches!(parents.first(), Some(Ty::Param { .. })) => {
                        let Ty::Param { name: p } = &parents[0] else {
                            unreachable!()
                        };
                        let table =
                            self.bound_table(p, family, &parents[1..]).ok_or_else(|| {
                                unsupported("a projected receiver without a member table")
                            })?;
                        let decl = trait_decl(self.cx, family)?;
                        let sigma = trait_subst(self.cx, family, parents)?;
                        let i = decl
                            .assoc_bounds
                            .iter()
                            .position(|(n, b)| {
                                n == name
                                    && b.r#trait == *r#trait
                                    && bound_at(self.cx, b, &[], &sigma, &vec![], &self.scope).args
                                        [..]
                                        == targs[1..]
                            })
                            .ok_or_else(|| {
                                unsupported("a projected receiver without this bound")
                            })?;
                        let field = data::Given::Receiver.field(self.cx, family)? + 1 + i;
                        let ptr =
                            self.entry_read(Place::local(table).deref().field(field), byte_ptr());
                        self.entry_cast(ptr, RTy::table(r#trait))
                    }
                    _ => return Ok(None),
                };
                if self.shared.is_none() && !types.is_empty() {
                    return Err(unsupported("a trait value"));
                }
                if let Some(g) = self.common_default(r#trait, m)? {
                    let sig = shared_sig(self.cx, self.read_sig(g))?;
                    let types: Vec<Ty> = targs.iter().chain(&types).cloned().collect();
                    let evs: Vec<c::Ev> =
                        f.evidence.iter().map(|e| self.close_evidence(e)).collect();
                    if self.can_pass(&sig, &types, &evs) {
                        return self
                            .call_shared_fn(g, &sig, &types, &evs, args, dest)
                            .map(Some);
                    }
                }
                let members = runtime_members(self.cx, r#trait)?;
                let k = members
                    .iter()
                    .position(|(n, _)| n == m)
                    .ok_or_else(|| unsupported("a member its trait does not declare"))?;
                let decl = members[k].1.clone();
                let member = (Name::new(r#trait), k);
                if !self.members.contains(&member) {
                    self.members.push(member);
                }
                let mut s = trait_subst(self.cx, r#trait, &targs)?;
                s.extend(bind(&decl.type_params, &types)?);
                // the member's own evidence, after the receiver's
                let own: Vec<c::Ev> = f
                    .own_evidence(&decl.type_params)
                    .iter()
                    .map(|e| self.close_evidence(e))
                    .collect();
                let es = c::kernel::evidence_for(&decl.type_params, &own);
                let closed = close_sig_ev(self.cx, &decl, &s, &es, &self.scope);
                // The entry finds the implementation's type arguments in the
                // table. The member's own follow: records, then tables.
                let mut out = SharedArgs::default();
                out.push(Operand::Read(Place::local(table)));
                for u in &types {
                    let r = self.record(u)?;
                    out.push(r);
                }
                for (p, u) in decl.type_params.iter().zip(&types) {
                    let mine = c::kernel::lookup(&es, p.name.as_str())
                        .cloned()
                        .unwrap_or_default();
                    for b in &bound_refs(self.cx, p) {
                        let e = self.cx.brought_ev(p, &mine, b);
                        let b = bound_at(self.cx, b, &decl.type_params, &s, &es, &self.scope);
                        let t = self.table_of(&b, u, e)?;
                        out.push(t);
                    }
                }
                if closed.params.len() != args.len() {
                    return Err(unsupported("a call with the wrong number of arguments"));
                }
                for (((_, (_, d)), (_, (mode, t))), a) in
                    decl.params.iter().zip(&closed.params).zip(args)
                {
                    self.declared_arg(*mode, d, t, a, &mut out)?;
                }
                let entry = Operand::Read(Place::local(table).deref().field(k));
                self.shared_result(&decl.ret, &closed.ret, dest, out, |args| {
                    Value::CallPtr(entry, args)
                })
                .map(Some)
            }
            Callee::Fn { g } => {
                // A call of an erased function leaves nothing to lower,
                // at any type arguments (`fn.erase`): the caller's
                // `target` settles it.
                if !types.iter().any(mentions_param) || self.cx.signature(g).is_none() {
                    return Ok(None);
                }
                let sig = &shared_sig(self.cx, self.read_sig(g))?;
                if self.shared.is_none() && sig.intrinsic.is_some() {
                    if sig.intrinsic == Some(c::Intrinsic::Drop)
                        && let (
                            [t],
                            [
                                CArg::Val {
                                    o: c::Operand::Move { p },
                                },
                            ],
                        ) = (types.as_slice(), args)
                    {
                        if self.is_dyn(t)
                            && let PlaceL::Dyn(l, _) = self.place(p)?
                        {
                            return self.drop_dyn(l, t).map(Some);
                        }
                        return self.payload_drop(t, p.clone()).map(Some);
                    }
                    return Err(unsupported("a primitive operation on an opened type"));
                }
                if sig.intrinsic == Some(c::Intrinsic::Drop) {
                    // `drop<T>(move p)` (`core.ctx.drop`): the drop entry of
                    // `T`'s record on `p`.
                    let ([t], [CArg::Val { o }]) = (types.as_slice(), args) else {
                        return Err(unsupported("a drop of other than one value"));
                    };
                    let l = self.dyn_source(o)?;
                    return Ok(Some(self.drop_dyn(l, t)?));
                }
                if let Some(c::Intrinsic::Mem { op }) = sig.intrinsic {
                    // A Corp can bring additional type arguments. The
                    // pointer in the checked signature selects the layout.
                    if matches!(
                        op,
                        c::MemOp::Load | c::MemOp::Take | c::MemOp::Store | c::MemOp::Offset
                    ) {
                        let subst = bind(&sig.type_params, &types)?;
                        let closed = sig.at(self.cx, &subst, &EvSubst::new(), &self.scope);
                        let Some((_, (_, Ty::Ptr { target }))) = closed.params.first() else {
                            return Err(unsupported("a memory operation without a pointer"));
                        };
                        return self
                            .mem_dyn(
                                op,
                                std::slice::from_ref(target.as_ref()),
                                &closed.ret,
                                args,
                                dest,
                            )
                            .map(Some);
                    }
                    let subst = bind(&sig.type_params, &types)?;
                    let closed = sig.at(self.cx, &subst, &EvSubst::new(), &self.scope);
                    return self.mem_dyn(op, &types, &closed.ret, args, dest).map(Some);
                }
                if sig.intrinsic.is_some() {
                    return Err(unsupported("a primitive operation at a type parameter"));
                }
                let evs: Vec<c::Ev> = f.evidence.iter().map(|e| self.close_evidence(e)).collect();
                self.call_shared_fn(g, sig, &types, &evs, args, dest)
                    .map(Some)
            }
        }
    }

    /// A call of the shared body of `g`, declared `sig`, at `types` and the
    /// evidence `evs` for its bounds there.
    pub(super) fn call_shared_fn(
        &mut self,
        g: &str,
        sig: &SharedSig,
        types: &[Ty],
        evs: &[c::Ev],
        args: &[CArg],
        dest: Option<Operand>,
    ) -> Result<Value> {
        let (closed, out) = self.shared_fn_args(sig, types, evs, args)?;
        let id = self.shared_callee(g);
        self.shared_result(&sig.ret, &closed.ret, dest, out, |args| {
            Value::Call(id, args)
        })
    }

    /// The signature of a scope's `enter`. Where the scope is a type
    /// parameter a shared body keeps, no implementation is chosen yet: it
    /// is the one the trait declares, as for any member called through a
    /// bound ([`Self::call_shared`]).
    pub(super) fn enter_sig(&mut self, f: &c::Target) -> Result<Option<RuntimeSig>> {
        if let Callee::Member {
            r#trait, args, m, ..
        } = &f.callee
        {
            let args: Vec<Ty> = args.iter().map(|t| self.close(t)).collect();
            if matches!(args.first(), Some(Ty::Param { .. })) {
                let members = runtime_members(self.cx, r#trait)?;
                let (_, sig) = members
                    .iter()
                    .find(|(n, _)| n == m)
                    .ok_or_else(|| unsupported("a member its trait does not declare"))?;
                let types: Vec<Ty> = f.types.iter().map(|t| self.close(t)).collect();
                let mut s = trait_subst(self.cx, r#trait, &args)?;
                s.extend(bind(&sig.type_params, &types)?);
                return Ok(Some(close_sig_in(self.cx, sig, &s, &self.scope)));
            }
        }
        Ok(self.target(f)?.map(|(_, _, _, sig)| sig))
    }

    /// The arguments of a call of `sig`'s shared body at `types`: their
    /// records, their bounds' member tables, then the arguments by the
    /// declared types. Also `sig` closed at `types`.
    fn shared_fn_args(
        &mut self,
        sig: &SharedSig,
        types: &[Ty],
        evs: &[c::Ev],
        args: &[CArg],
    ) -> Result<(RuntimeSig, SharedArgs)> {
        let s = bind(&sig.type_params, types)?;
        let es = c::kernel::evidence_for(&sig.type_params, evs);
        let closed = sig.at(self.cx, &s, &es, &self.scope);
        let mut out = SharedArgs::default();
        for t in types {
            let r = self.record(t)?;
            out.push(r);
        }
        for (p, t) in sig.type_params.iter().zip(types) {
            let mine = c::kernel::lookup(&es, p.name.as_str())
                .cloned()
                .unwrap_or_default();
            for b in &bound_refs(self.cx, p) {
                let e = self.cx.brought_ev(p, &mine, b);
                let b = bound_at(self.cx, b, &sig.type_params, &s, &es, &self.scope);
                if drop_bound(self.cx, &b.r#trait).is_some() {
                    if e == Some(c::kernel::discard_ev(t.clone()))
                        || matches!((t, &e), (Ty::Param { name }, Some(c::Ev::Bound { recv, via, .. }))
                            if t == recv && via.is_empty() && self.shared_discard(name, &b.r#trait))
                    {
                        continue;
                    }
                    return Err(unsupported(
                        "a shared call with a permission-bearing Drop bound",
                    ));
                }
                let table = self.table_of(&b, t, e)?;
                out.push(table);
            }
        }
        for words in self.layout_args(sig, &s, &es)? {
            out.push(words);
        }
        if closed.params.len() != args.len() {
            return Err(unsupported("a call with the wrong number of arguments"));
        }
        // The shared body's ABI follows the declared types: a parameter of
        // generic type comes by address, even where this call's argument is
        // of a concrete type.
        for (((_, (_, decl)), (_, (mode, t))), a) in sig.params.iter().zip(&closed.params).zip(args)
        {
            self.declared_arg(*mode, decl, t, a, &mut out)?;
        }
        Ok((closed, out))
    }

    /// `hold x = f(..)` in a shared body, where `f` is called at dynamic
    /// type arguments: a call of its shared body, each yielded place bound
    /// by the pointer it comes back as. False for any other hold.
    pub(super) fn hold_shared(
        &mut self,
        x: &str,
        f: &c::Target,
        args: &[CArg],
        out: &mut Vec<StmtId>,
    ) -> Result<bool> {
        if self.shared.is_none() && self.opened.is_empty() {
            return Ok(false);
        }
        let types: Vec<Ty> = f.types.iter().map(|t| self.close(t)).collect();
        let g = match &f.callee {
            Callee::Member { args: targs, .. } => {
                if targs.iter().any(|t| mentions_param(&self.close(t))) {
                    return Err(unsupported(
                        "a trait member that returns places, through a bound",
                    ));
                }
                return Ok(false);
            }
            Callee::Fn { g } if types.iter().any(mentions_param) => g,
            Callee::Fn { .. } => return Ok(false),
        };
        let start = self.stmts.len();
        let sig = &shared_sig(self.cx, self.read_sig(g))?;
        if matches!(
            sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::CoerceRef | c::MemOp::CoerceMut
            })
        ) {
            self.hold_coerce(x, &types, args)?;
            self.flush(start, out);
            return Ok(true);
        }
        if matches!(
            sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::View | c::MemOp::ViewMut
            })
        ) {
            self.hold_view(x, &types, args)?;
            self.flush(start, out);
            return Ok(true);
        }
        // `via`, `via_mut` at a type parameter: the dynamic place at the
        // pointer.
        if matches!(
            sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::Via | c::MemOp::ViaMut
            })
        ) {
            let (Some(t), Some(p)) = (types.first(), args.first()) else {
                return Err(unsupported("via without its pointer"));
            };
            let r = self.temp(byte_ptr());
            let v = self.ptr_arg(t, p)?;
            self.emit(Stmt::Assign(Place::local(r), Value::Use(v)));
            self.flush(start, out);
            self.names.insert(x.to_string(), Bind::Dyn(r, t.clone()));
            return Ok(true);
        }
        if matches!(
            sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::StaticGet
            })
        ) {
            let (Some(t), Some(h)) = (types.first(), args.first()) else {
                return Err(unsupported("a static's place without its address"));
            };
            if matches!(t, Ty::Slice { .. }) {
                return Err(unsupported("a slice of a generic type, shared"));
            }
            let r = self.temp(byte_ptr());
            let target = Box::new(t.clone());
            let v = self.handle_arg(&Ty::Static { target }, h)?;
            self.emit(Stmt::Assign(Place::local(r), Value::Use(v)));
            self.flush(start, out);
            self.names.insert(x.to_string(), Bind::Dyn(r, t.clone()));
            return Ok(true);
        }
        // a cell has the bytes of its content
        if matches!(
            sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::CellGet | c::MemOp::CellGetMut
            })
        ) {
            let (Some(t), Some(CArg::Shr { p })) = (types.first(), args.first()) else {
                return Err(unsupported("a cell's content without its place"));
            };
            let PlaceL::Dyn(l, _) = self.place(p)? else {
                return Err(unsupported("a cell of a known type"));
            };
            self.flush(start, out);
            self.names.insert(x.to_string(), Bind::Dyn(l, t.clone()));
            return Ok(true);
        }
        let evs: Vec<c::Ev> = f.evidence.iter().map(|e| self.close_evidence(e)).collect();
        self.hold_shared_fn(x, (g, sig), &types, &evs, args, out)?;
        Ok(true)
    }

    /// `hold x = g(..)` by a call of the shared body of `g`, declared `sig`.
    pub(super) fn hold_shared_fn(
        &mut self,
        x: &str,
        (g, sig): (&str, &SharedSig),
        types: &[Ty],
        evs: &[c::Ev],
        args: &[CArg],
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        let start = self.stmts.len();
        let FnResult::Places { components: decl } = &sig.ret else {
            return Err(unsupported("a hold of a call that yields no place"));
        };
        let (closed, call_args) = self.shared_fn_args(sig, types, evs, args)?;
        let FnResult::Places { components } = &closed.ret else {
            unreachable!("closing keeps a result's form")
        };
        let rt = shared_places_rty(self.cx, decl)?;
        let r = self.temp(rt);
        let id = self.shared_callee(g);
        let SharedArgs { args, put_back } = call_args;
        self.emit(Stmt::Assign(Place::local(r), Value::Call(id, args)));
        self.put_back(put_back);
        let yielded = self.yielded(r, decl, components)?;
        self.flush(start, out);
        let bind = match (yielded.as_slice(), components.as_slice()) {
            ([y], [(_, t)]) => match y {
                Yielded::Typed(p) => Bind::Place(Place::local(*p).deref(), t.clone()),
                Yielded::Dyn(l) => Bind::Dyn(*l, t.clone()),
                Yielded::Erased => Bind::Erased(t.clone()),
            },
            _ => {
                let whole = Ty::tuple(components.iter().map(|c| c.1.clone()).collect());
                let parts = yielded.iter().zip(components).map(|(y, (_, t))| match y {
                    Yielded::Typed(p) => Bind::Place(Place::local(*p).deref(), t.clone()),
                    Yielded::Dyn(l) => Bind::Dyn(*l, t.clone()),
                    Yielded::Erased => Bind::Erased(t.clone()),
                });
                // Only a group holds a place of a generic type.
                if yielded.iter().any(|y| matches!(y, Yielded::Dyn(_))) {
                    Bind::Group(parts.collect(), whole)
                } else {
                    let parts = parts.map(|b| match b {
                        Bind::Place(p, _) => Some(p),
                        _ => None,
                    });
                    Bind::Split(parts.collect(), whole)
                }
            }
        };
        self.names.insert(x.to_string(), bind);
        Ok(())
    }

    /// The places a shared body yielded into `r` (of `shared_places_rty` at
    /// `decl`), each as seen at its type `closed` in the caller.
    fn yielded(
        &mut self,
        r: LocalId,
        decl: &[(bool, Ty)],
        closed: &[(bool, Ty)],
    ) -> Result<Vec<Yielded>> {
        let mut runtime = vec![];
        for (_, d) in decl {
            runtime.push(mentions_param(d) || self.cx.rty(d)?.is_runtime());
        }
        let several = runtime.iter().filter(|b| **b).count() != 1;
        let mut out = vec![];
        let mut i = 0;
        for (((_, d), (_, t)), present) in decl.iter().zip(closed).zip(runtime) {
            if !present {
                out.push(Yielded::Erased);
                continue;
            }
            let field = if several {
                Place::local(r).then(Proj::Field(i))
            } else {
                Place::local(r)
            };
            i += 1;
            if !mentions_param(d) {
                let rt = self.rty(t)?;
                let l = self.temp(RTy::ptr(rt));
                self.emit(Stmt::Assign(
                    Place::local(l),
                    Value::Use(Operand::Read(field)),
                ));
                out.push(Yielded::Typed(l));
                continue;
            }
            let b = self.temp(byte_ptr());
            self.emit(Stmt::Assign(
                Place::local(b),
                Value::Use(Operand::Read(field)),
            ));
            if self.is_dyn(t) {
                out.push(Yielded::Dyn(b));
                continue;
            }
            let rt = self.rty(t)?;
            out.push(if rt.is_runtime() {
                Yielded::Typed(self.typed_pointer(b, rt))
            } else {
                Yielded::Erased
            });
        }
        Ok(out)
    }

    pub(super) fn release_opened_slots(&mut self, depth: usize) {
        if let Some(&mark) = self.opened_marks.get(depth) {
            self.emit(Stmt::SlotRelease(Operand::Read(Place::local(mark))));
        }
    }

    /// Free all slots on an accessor return.
    pub(super) fn release_slots(&mut self) {
        if let Some(sh) = &self.shared {
            let mark = sh.mark;
            self.emit(Stmt::SlotRelease(Operand::Read(Place::local(mark))));
        } else {
            self.release_opened_slots(0);
        }
    }

    /// The shared body of a generic function, as a callee.
    fn shared_callee(&mut self, g: &str) -> usize {
        self.callee_id(g, vec![], vec![], InstanceKey::Shared(g.into()))
    }

    /// `return o` in a shared body: a dynamic result is copied out; the
    /// slots made on entry are freed.
    pub(super) fn ret_shared(
        &mut self,
        o: &c::Operand,
        start: usize,
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        let result = match self.sh().out.clone() {
            Some((dst, t)) => {
                let src = self.dyn_source(o)?;
                let (size, _) = self.witness(&t)?;
                self.emit(Stmt::CopyBytes(
                    Operand::Read(Place::local(dst)),
                    Operand::Read(Place::local(src)),
                    size,
                ));
                Operand::Unit
            }
            None => match self.operand(o)? {
                // Kept in a temporary: the slots it may read are freed below.
                Some(v) if self.sh().result.is_runtime() => {
                    let rt = self.sh().result;
                    let tmp = self.temp(rt);
                    self.emit(Stmt::Assign(Place::local(tmp), Value::Use(v)));
                    Operand::Read(Place::local(tmp))
                }
                _ => Operand::Unit,
            },
        };
        let mark = self.sh().mark;
        self.emit(Stmt::SlotRelease(Operand::Read(Place::local(mark))));
        self.flush(start, out);
        let id = self.emit(Stmt::Return(result));
        out.push(id);
        Ok(())
    }

    /// `case o of ..` where `o` is dynamic, its address in `l`: an `if` on
    /// its tag per arm, each arm's names bound to its payload's places.
    pub(super) fn case_dyn(
        &mut self,
        l: LocalId,
        t: &Ty,
        arms: &[(String, c::CaseArm)],
        start: usize,
        out: &mut Vec<StmtId>,
    ) -> Result<StmtId> {
        let variants = self.cx.enum_variants(t)?;
        let layout = self.layout(t)?;
        let tag = self.dyn_tag(l, &layout);
        self.flush(start, out);
        let saved = self.names.clone();
        let mut lowered = vec![];
        for (i, (v, (binds, body))) in arms.iter().enumerate() {
            let vi = variants
                .iter()
                .position(|(n, _)| n == v)
                .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
            let arm_start = self.stmts.len();
            for (j, (x, ft)) in binds.iter().flatten().zip(&variants[vi].1).enumerate() {
                let bind = match layout.variants[vi][j].clone() {
                    None => Bind::Erased(ft.clone()),
                    Some(at) => match self.dyn_part(l, at, ft.clone())? {
                        PlaceL::Dyn(p, t) => Bind::Dyn(p, t),
                        PlaceL::Whole(p, t) => Bind::Place(p, t),
                        _ => unreachable!(),
                    },
                };
                self.names.insert(x.clone(), bind);
            }
            let mut pre = vec![];
            self.flush(arm_start, &mut pre);
            let body = self.nested(i, body)?;
            pre.push(body);
            let arm = self.emit(Stmt::Block(pre));
            self.names = saved.clone();
            lowered.push((vi, arm));
        }
        self.tag_chain(&layout, tag, lowered)
    }

    /// `if c { yes } else { no }`, neither of them in the block around it.
    fn branch(&mut self, c: Operand, yes: Stmt, no: Stmt) -> StmtId {
        let (yes, no) = (self.emit(yes), self.emit(no));
        self.branch_arms.extend([yes.0, no.0]);
        self.emit(Stmt::If(c, yes, no))
    }

    /// Which variant the dynamic enum whose address is in `l` is, read into a
    /// temporary: its declared tag, or the position of the variant.
    fn dyn_tag(&mut self, l: LocalId, layout: &Layout) -> LocalId {
        use super::enum_layout::result as r;
        let u64t = RTy::int(64, false);
        let (table, at, bytes) = match &layout.tag {
            Tag::Computed {
                table, at, bytes, ..
            } => (table, at, bytes),
            tag => {
                let Tag::Declared { bits, .. } = tag else {
                    unreachable!("a case of an enum")
                };
                let rt = RTy::int(*bits, false);
                let tag = self.offset(l, self.cx.usize_const(0), rt);
                let v = self.temp(rt);
                let read = Value::Use(Operand::Read(Place::local(tag).deref()));
                self.emit(Stmt::Assign(Place::local(v), read));
                return v;
            }
        };
        let word = |i: usize| Operand::Read(table.clone().element(Index::Literal(i as u64)));
        let big = self.big_endian();
        let pair = RTy::array(u64t, 2);
        let n = self.temp(pair);
        let zero = Value::Array(vec![u64_const(0), u64_const(0)]);
        self.emit(Stmt::Assign(Place::local(n), zero));
        let to = self.address_of(Place::local(n), pair);
        let to = self.byte_address(to);
        let from = self.offset(l, at.clone(), RTy::int(8, false));
        let from = Operand::Read(Place::local(from));
        let to = match big {
            true => self.last_bytes(to, bytes.clone()),
            false => to,
        };
        self.emit(Stmt::CopyBytes(to, from, bytes.clone()));
        let prim = |fx: &mut Self, op, mode, a, b, rt| {
            let t = fx.temp(rt);
            let id = fx.emit(Stmt::Assign(Place::local(t), Value::Prim(op, mode, a, b)));
            (Operand::Read(Place::local(t)), id)
        };
        // the lowest 8 bytes of the 16
        let n = Operand::Read(Place::local(n).element(Index::Literal(big.into())));
        let wraps = Overflow::Wrapping;
        let (n, _) = prim(self, Op::Sub, wraps, n, word(r::FIRST), u64t);
        let (n, _) = prim(self, Op::BitAnd, Overflow::Checked, n, word(r::MASK), u64t);
        let less = Overflow::Checked;
        let (is, _) = prim(self, Op::Lt, less, n.clone(), word(r::COUNT), RTy::bool());
        let v = self.temp(u64t);
        let (sum, id) = prim(self, Op::Add, wraps, n, word(r::FROM), u64t);
        let set = self.emit(Stmt::Assign(Place::local(v), Value::Use(sum)));
        self.branch_arms.extend([id.0, set.0]);
        self.branch(
            is,
            Stmt::Block(vec![id, set]),
            Stmt::Assign(Place::local(v), Value::Use(word(r::HELD))),
        );
        v
    }

    pub(super) fn big_endian(&self) -> bool {
        self.cx.target.endian == proverb_target::Endian::Big
    }

    /// Where the last `bytes` bytes of 16 at this address start.
    fn last_bytes(&mut self, address: Operand, bytes: Operand) -> Operand {
        let skipped = self.temp(self.cx.usize_rty());
        let sixteen = self.cx.usize_const(16);
        let v = Value::Prim(Op::Sub, Overflow::Wrapping, sixteen, bytes);
        self.emit(Stmt::Assign(Place::local(skipped), v));
        let to = self.temp(byte_ptr());
        let v = Value::Offset(address, Operand::Read(Place::local(skipped)));
        self.emit(Stmt::Assign(Place::local(to), v));
        Operand::Read(Place::local(to))
    }

    /// Say that the dynamic enum whose address is in `l` is variant `v`, whose
    /// payload is written after.
    fn write_tag(&mut self, l: LocalId, layout: &Layout, v: usize) {
        use super::enum_layout::{NUMBER, NUMBER_BYTES};
        match &layout.tag {
            Tag::None => {}
            Tag::Declared { bits, .. } => {
                let rt = RTy::int(*bits, false);
                let tag = self.offset(l, self.cx.usize_const(0), rt);
                let tag = Place::local(tag).deref();
                self.emit(Stmt::Assign(tag, Value::Use(layout.tag_value(v))));
            }
            Tag::Computed {
                table, at, starts, ..
            } => {
                let u64t = RTy::int(64, false);
                let word = |i| {
                    table
                        .clone()
                        .element(Index::Literal((starts[v] + i) as u64))
                };
                let from = self.address_of(word(NUMBER), u64t);
                let from = self.byte_address(from);
                let to = self.offset(l, at.clone(), RTy::int(8, false));
                let mut bytes = Operand::Read(word(NUMBER_BYTES));
                if self.cx.target.pointer_width.bits() != 64 {
                    let usize = self.cx.usize_rty();
                    let (ty, t) = (self.type_id(usize), self.temp(usize));
                    let v = Value::Convert(Overflow::Checked, bytes, ty);
                    self.emit(Stmt::Assign(Place::local(t), v));
                    bytes = Operand::Read(Place::local(t));
                }
                let from = match self.big_endian() {
                    true => self.last_bytes(from, bytes.clone()),
                    false => from,
                };
                let to = Operand::Read(Place::local(to));
                self.emit(Stmt::CopyBytes(to, from, bytes));
            }
        }
    }

    /// `case p of ..` on a dynamic place whose address is in `l`, its arms
    /// reaching the payload through `p` (`core.syntax.case-place`).
    pub(super) fn case_place_dyn(
        &mut self,
        l: LocalId,
        t: &Ty,
        arms: &[(String, c::Stmt)],
        start: usize,
        out: &mut Vec<StmtId>,
    ) -> Result<StmtId> {
        let variants = self.cx.enum_variants(t)?;
        let layout = self.layout(t)?;
        let tag = self.dyn_tag(l, &layout);
        self.flush(start, out);
        let saved = self.names.clone();
        let mut lowered = vec![];
        for (i, (v, body)) in arms.iter().enumerate() {
            let vi = variants
                .iter()
                .position(|(n, _)| n == v)
                .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
            let body = self.nested(i, body)?;
            self.names = saved.clone();
            lowered.push((vi, body));
        }
        self.tag_chain(&layout, tag, lowered)
    }

    /// The arms of a case on `tag`, which are exhaustive
    /// (`core.check.case`): the last is the `else` of a test of each
    /// other's tag.
    fn tag_chain(
        &mut self,
        layout: &Layout,
        tag: LocalId,
        mut lowered: Vec<(usize, StmtId)>,
    ) -> Result<StmtId> {
        let (_, mut chain) = lowered
            .pop()
            .ok_or_else(|| unsupported("a case with no arms"))?;
        for (vi, arm) in lowered.into_iter().rev() {
            let is = self.temp(RTy::bool());
            let test = self.emit(Stmt::Assign(
                Place::local(is),
                Value::Prim(
                    Op::Eq,
                    Overflow::Checked,
                    Operand::Read(Place::local(tag)),
                    layout.tag_value(vi),
                ),
            ));
            let branch = self.emit(Stmt::If(Operand::Read(Place::local(is)), arm, chain));
            chain = self.emit(Stmt::Block(vec![test, branch]));
        }
        Ok(chain)
    }
}

/// The shared body of a generic function: its type parameters stay
/// parameters, each given by witnesses and member tables at run time.
pub(crate) fn lower_shared(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let sig = &shared_sig(cx, cx.signature(&inst.name))?;
    let mut fx = Fx::new(cx, vec![]);
    fx.scope = sig.type_params.clone();
    let u64t = cx.usize_rty();
    let mut params = vec![];
    let mut tables = vec![];
    let mut records = FxMap::default();
    for p in &sig.type_params {
        let r = fx.new_local(&format!("{}.record", p.name), byte_ptr());
        params.push(Param {
            local: r,
            mode: Mode::Value,
            limits: None,
            apart: true,
        });
        records.insert(p.name, r);
    }
    for p in &sig.type_params {
        for b in bound_refs(fx.cx, p) {
            if drop_bound(cx, &b.r#trait).is_some() {
                continue;
            }
            let l = fx.new_local(
                &format!("{}.{}", p.name, b.r#trait),
                RTy::ptr(RTy::table(&b.r#trait)),
            );
            params.push(Param {
                local: l,
                mode: Mode::Value,
                limits: None,
                apart: true,
            });
            tables.push(TableSlot {
                param: p.name.to_string(),
                bound: own_bound(cx, &b, &fx.scope),
                local: l,
            });
        }
    }
    let mut layouts = vec![];
    for (i, t) in sig.layouts.iter().enumerate() {
        let words = RTy::ptr(words_rty(cx, t)?);
        let l = fx.new_local(&format!("layout{i}"), words);
        params.push(Param {
            local: l,
            mode: Mode::Value,
            limits: None,
            apart: true,
        });
        layouts.push((t.clone(), l));
    }
    let mut dyn_params = vec![];
    for (x, (mode, t)) in &sig.params {
        if mentions_param(t) {
            let l = fx.new_local(x, byte_ptr());
            params.push(Param {
                local: l,
                mode: Mode::Value,
                limits: None,
                apart: true,
            });
            dyn_params.push((x.clone(), l, t.clone()));
        } else {
            fx.param(x, *mode, t, &mut params)?;
        }
    }
    let (out, result) = match &sig.ret {
        FnResult::Owned { ty: ret } if mentions_param(ret) => {
            let l = fx.new_local("out", byte_ptr());
            params.push(Param {
                local: l,
                mode: Mode::Value,
                limits: None,
                apart: true,
            });
            (Some((l, ret.clone())), RTy::unit())
        }
        FnResult::Owned { .. } => (None, result_rty(cx, &sig.ret)?),
        // An accessor: a pointer per place, a byte pointer where generic.
        FnResult::Places { components } => (None, shared_places_rty(cx, components)?),
    };
    let mark = fx.new_local("mark", u64t);
    fx.shared = Some(Shared {
        params: FxMap::default(),
        records: records.clone(),
        built: vec![],
        tables,
        given: layouts,
        out,
        mark,
        prologue: vec![],
        prologue_ids: HashSet::new(),
        layouts: vec![],
        spares: vec![],
        result,
    });
    fx.entry(Stmt::Assign(Place::local(mark), Value::SlotMark));
    for p in &sig.type_params {
        fx.load_witness(&p.name, records[&p.name]);
    }
    for (x, l, t) in dyn_params {
        fx.names.insert(x, Bind::Dyn(l, t));
    }
    let result_id = fx.type_id(result);
    let body = match cx.body(&inst.name) {
        Some(b) => fx.block(&b)?,
        None => return Err(unsupported("a bodiless generic function, shared")),
    };
    let mut all = fx.sh().prologue.clone();
    all.push(body);
    let body = fx.emit(Stmt::Block(all));
    let name = format!("{}<shared>", inst.name);
    Ok(fx.finish(
        name,
        crate::Linkage::Internal,
        params,
        result_id,
        Some(body),
    ))
}

impl Fx<'_, '_> {
    /// The position among the tables the function refers to of `key` at
    /// the concrete type `t`, added with the evidence `e` for its trait
    /// there when first asked for.
    fn table_slot(&mut self, key: Table, t: &Ty, e: Option<c::Ev>) -> usize {
        match self.tables.iter().position(|(r, u, _)| *r == key && u == t) {
            Some(k) => k,
            None => {
                self.tables.push((key, t.clone(), e.into_iter().collect()));
                self.tables.len() - 1
            }
        }
    }

    /// The address of the member table of the bound `b`, its arguments
    /// concrete, at concrete type `t`.
    fn table_address(&mut self, b: &c::Bound, t: &Ty, e: Option<c::Ev>) -> Operand {
        let rt = RTy::table(&b.r#trait);
        let (s, _) = self.static_table(Table::Members(b.clone().into()), t, rt, e);
        s
    }

    /// The address of the static the linker makes for `key` at the
    /// concrete type `t`, of type `*rt`, and the statement that takes it.
    fn static_table(&mut self, key: Table, t: &Ty, rt: RTy, e: Option<c::Ev>) -> (Operand, StmtId) {
        let k = self.table_slot(key, t, e);
        let tmp = self.temp(RTy::ptr(rt));
        let table = self.data_place(super::Data::Table(k));
        let s = self.emit(Stmt::Assign(Place::local(tmp), Value::Address(table)));
        (Operand::Read(Place::local(tmp)), s)
    }

    /// The record of the concrete type `t` (a static), as a byte pointer.
    fn static_record(&mut self, t: &Ty) -> Operand {
        let (a, _) = self.static_table(Table::Record, t, RTy::record(0), None);
        self.byte_cast(a)
    }

    /// The drop entry of every record of a type with no cleanup.
    pub(super) fn record_drop_none(&mut self) -> usize {
        let key = InstanceKey::RecordDrop(None);
        self.callee_id(RECORD_DROP_NONE, vec![], vec![], key)
    }

    /// `v`, a pointer to a `pointee`, as a byte pointer in a temporary set
    /// on entry.
    fn entry_byte_cast(&mut self, v: Value, pointee: RTy) -> Operand {
        let p = self.temp(RTy::ptr(pointee));
        self.entry(Stmt::Assign(Place::local(p), v));
        let bp = byte_ptr();
        let bid = self.type_id(bp);
        let b = self.temp(bp);
        self.entry(Stmt::Assign(
            Place::local(b),
            Value::PointerCast(Operand::Read(Place::local(p)), bid),
        ));
        Operand::Read(Place::local(b))
    }

    /// The record of `t` as a byte pointer. In a body at closed types it is
    /// that type's static, in a shared body it is made on entry once: a type parameter's own; a concrete type's static; else
    /// one made in the frame from the layout of `t` and the records of its
    /// type arguments.
    pub(super) fn record(&mut self, t: &Ty) -> Result<Operand> {
        if self.shared.is_none() && self.opened.is_empty() {
            if mentions_param(t) {
                return Err(unsupported("a trait value"));
            }
            return Ok(self.static_record(t));
        }
        if let Ty::Param { name } = t {
            // An opening binds its record at the open site, even in a
            // specialized caller. It cannot be hoisted to the prologue.
            if let Some(w) = self.opened_witness(name) {
                return Ok(Operand::Read(Place::local(w.record)));
            }
            let l = *self
                .shared
                .as_ref()
                .ok_or_else(|| unsupported("a type parameter outside its opening"))?
                .records
                .get(name)
                .ok_or_else(|| unsupported("a type parameter of another function"))?;
            return Ok(Operand::Read(Place::local(l)));
        }
        // An opened compound in a specialized caller gets a record in
        // this frame at the call site. Never cache it across openings or
        // put it in a package, which can outlive the call.
        let local = self.shared.is_none() || self.opened_layout(t);
        if local {
            if !mentions_param(t) {
                return Ok(self.static_record(t));
            }
            if !matches!(
                t,
                Ty::Named { .. }
                    | Ty::Tuple { .. }
                    | Ty::Ptr { .. }
                    | Ty::Array { .. }
                    | Ty::Assoc { .. }
            ) {
                return Err(unsupported("a compound record containing an opened type"));
            }
        } else if let Some((_, o)) = self.sh().built.iter().find(|(u, _)| u == t) {
            return Ok(o.clone());
        }
        let o = if !local && !self.is_dyn(t) {
            let k = self.table_slot(Table::Record, t, None);
            let table = self.data_place(super::Data::Table(k));
            self.entry_byte_cast(Value::Address(table), RTy::record(0))
        } else {
            let (size, align) = self.witness(t)?;
            // A const argument has no record: the glue is of its number.
            let args: Vec<&Ty> = match t {
                Ty::Named { args, .. } => args.iter().filter(|u| !is_const(u)).collect(),
                Ty::Tuple { elems, .. } => elems.iter().collect(),
                Ty::Array { elem, .. } => vec![elem.as_ref()],
                _ => vec![],
            };
            let mut recs = vec![];
            for u in &args {
                recs.push(self.record(u)?);
            }
            // After the records, the member tables of the bounds the type
            // declares on each parameter, which its shared glue needs.
            let ps = decl_params(self.cx, t);
            let s: Subst = (ps.iter().filter(|p| !p.r#const))
                .map(|p| p.name)
                .zip(args.iter().map(|u| (*u).clone()))
                .collect();
            // the evidence the type carries for those bounds
            // (`core.check.evidence`)
            let held: Vec<c::Ev> = match t {
                Ty::Named { evidence, .. } => {
                    evidence.0.iter().map(|e| self.close_evidence(e)).collect()
                }
                _ => vec![],
            };
            let es = c::kernel::evidence_for(ps, &held);
            for (p, u) in ps.iter().filter(|p| !p.r#const).zip(&args) {
                let mine = c::kernel::lookup(&es, p.name.as_str())
                    .cloned()
                    .unwrap_or_default();
                for b in &bound_refs(self.cx, p) {
                    let e = self.cx.brought_ev(p, &mine, b);
                    let b = bound_at(self.cx, b, ps, &s, &es, &self.scope);
                    recs.push(if local {
                        let table = self.table_of(&b, u, e)?;
                        self.byte_cast(table)
                    } else {
                        self.entry_table(&b, u, e)?
                    });
                }
            }
            let drop = self.record_drop_dyn(t)?;
            let spares = self.spares(t)?;
            let integer = self.integer(t)?;
            let n = recs.len();
            let rec = self.temp(RTy::record(n));
            let at = |i| Place::local(rec).field(i);
            let mut assign = |i, v| {
                let stmt = Stmt::Assign(at(i), v);
                if local {
                    self.emit(stmt);
                } else {
                    self.entry(stmt);
                }
            };
            let words = [size, align, drop]
                .into_iter()
                .chain(spares)
                .chain([integer]);
            for (i, field) in words.enumerate() {
                assign(i, Value::Use(field));
            }
            if n > 0 {
                assign(RECORD, Value::Array(recs));
            }
            if local {
                let addr = self.address_of(Place::local(rec), RTy::record(n));
                return Ok(self.byte_address(addr));
            }
            self.entry_byte_cast(Value::Address(Place::local(rec)), RTy::record(n))
        };
        self.sh().built.push((t.clone(), o.clone()));
        Ok(o)
    }

    /// The drop entry of the record of the dynamic type `t`, not a type
    /// parameter: none for a plain type; an associated type's from its
    /// bound's member table; for a struct, enum or tuple, the shared glue of
    /// its constructor, which reads its arguments' records from the record.
    fn record_drop_dyn(&mut self, t: &Ty) -> Result<Operand> {
        if self.cx.plain(t) {
            return Ok(Operand::Function(self.record_drop_none()));
        }
        match t {
            Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } => {
                let Some(Ty::Param { name: p }) = args.first() else {
                    return Err(unsupported("an associated type of a generic type"));
                };
                let (table, at) = self.assoc_entry(p, r#trait, &args[1..], name)?;
                Ok(self.entry_read(Place::local(table).deref().field(at + 2), record_drop_abi()))
            }
            Ty::Named { .. } | Ty::Tuple { .. } | Ty::Array { .. } => {
                let (name, open, key) = open_ctor(self.cx, t)?;
                let id = self.callee_id(&name, vec![open], vec![], key);
                Ok(Operand::Function(id))
            }
            _ => Err(unsupported("the drop of a value of this generic type")),
        }
    }

    /// The member table of `trait` at `u`, as a byte pointer made on
    /// entry: a type parameter's from its bound; a concrete type's static.
    fn entry_table(&mut self, b: &c::Bound, u: &Ty, e: Option<c::Ev>) -> Result<Operand> {
        let pointee = RTy::table(&b.r#trait);
        let v = match u {
            Ty::Param { name } => {
                let l = self
                    .bound_table(name, &b.r#trait, &b.args)
                    .ok_or_else(|| unsupported("a bound the caller does not have"))?;
                Value::Use(Operand::Read(Place::local(l)))
            }
            _ if !self.is_dyn(u) && !b.args.iter().any(|a| self.is_dyn(a)) => {
                let k = self.table_slot(Table::Members(b.clone().into()), u, e);
                Value::Address(self.data_place(super::Data::Table(k)))
            }
            _ => {
                return Err(unsupported(
                    "a bound at a type argument that is not a parameter",
                ));
            }
        };
        Ok(self.entry_byte_cast(v, pointee))
    }

    /// The value at `p`, of runtime type `rt`, read into a temporary on
    /// entry.
    fn entry_read(&mut self, p: Place, rt: RTy) -> Operand {
        let t = self.temp(rt);
        self.entry(Stmt::Assign(Place::local(t), Value::Use(Operand::Read(p))));
        Operand::Read(Place::local(t))
    }

    /// The type record at the byte pointer `r`, as a place.
    fn entry_record(&mut self, r: Operand) -> Place {
        let rp = self.temp(RTy::ptr(RTy::record(0)));
        let pid = self.type_id(RTy::ptr(RTy::record(0)));
        self.entry(Stmt::Assign(Place::local(rp), Value::PointerCast(r, pid)));
        Place::local(rp).deref()
    }

    /// The size and alignment of type parameter `p`, loaded on entry from
    /// its record, the byte pointer in `r`.
    fn load_witness(&mut self, p: &str, r: LocalId) {
        let record = self.entry_record(Operand::Read(Place::local(r)));
        let size = self.entry_u64(Value::Use(Operand::Read(record.clone().field(0))));
        let align = self.entry_u64(Value::Use(Operand::Read(record.field(1))));
        self.sh().params.insert(p.to_string(), (size, align));
    }

    /// The end of the dynamic value at the address in `l`, of type `t`
    /// (`core.ctx.drop`): a call of the drop entry of `t`'s record.
    fn drop_dyn(&mut self, l: LocalId, t: &Ty) -> Result<Value> {
        let r = self.record(t)?;
        let rp = self.temp(RTy::ptr(RTy::record(0)));
        let pid = self.type_id(RTy::ptr(RTy::record(0)));
        self.emit(Stmt::Assign(
            Place::local(rp),
            Value::PointerCast(r.clone(), pid),
        ));
        let entry = Operand::Read(Place::local(rp).deref().field(2));
        Ok(Value::CallPtr(
            entry,
            vec![Arg::Value(r), Arg::Value(Operand::Read(Place::local(l)))],
        ))
    }

    /// The shared glue's work on the dynamic value at the address in `x`,
    /// of type `t`: its `Drop` implementation's function, through its shared
    /// body; else the end of each part that may have cleanup, in order; for
    /// an enum, those of the variant it holds.
    fn glue_dyn(&mut self, x: LocalId, t: &Ty) -> Result<StmtId> {
        if let (Some(f), Ty::Named { args, .. }) = (self.cx.drop_fn(t), t) {
            let sig = self
                .read_sig(f)
                .ok_or_else(|| unsupported("a call of a function the program does not declare"))?;
            let closed = close_sig(self.cx, &sig, &bind(&sig.type_params, args)?, &vec![]);
            // Nothing calls the glue of a type whose `drop` asks or gives
            // (`values.drop.discard`).
            let Some(given) = super::drops_freely(&closed) else {
                return Ok(self.emit(Stmt::Block(vec![])));
            };
            let mut out = vec![];
            for u in args {
                let r = self.record(u)?;
                out.push(Arg::Value(r));
            }
            // The drop takes the type's own parameters with its bounds
            // (`core.check.drop-def`), whose tables the glue loaded.
            let subst = bind(&sig.type_params, args)?;
            for (p, u) in sig.type_params.iter().zip(args) {
                for b in bound_refs(self.cx, p) {
                    // the arguments are parameters, whose associated types
                    // the scope's bounds fix
                    let b = bound_at(self.cx, &b, &[], &subst, &vec![], &self.scope);
                    let Ty::Param { name } = u else {
                        unreachable!("an open constructor");
                    };
                    let table = self
                        .bound_table(name, &b.r#trait, &b.args)
                        .ok_or_else(|| unsupported("a bound the caller does not have"))?;
                    out.push(Arg::Value(Operand::Read(Place::local(table))));
                }
            }
            out.push(Arg::Value(Operand::Read(Place::local(x))));
            let start = self.stmts.len();
            let shared = shared_sig(self.cx, Some(sig))?;
            let lent = shared.params.iter().zip(&closed.params).enumerate();
            for (i, (declared, (_, (mode, t)))) in lent.skip(1) {
                if mentions_param(&declared.1.1) {
                    let b = self.no_bytes();
                    out.push(Arg::Value(b));
                    continue;
                }
                let x = format!("$dropped{i}");
                self.names.insert(x.clone(), super::nothing(t));
                let p = c::Place::Loc { x };
                let a = match mode {
                    CMode::Shr => CArg::Shr { p },
                    _ => CArg::Mut { p },
                };
                self.arg(*mode, t, &a, &mut out)?;
            }
            let g = self.shared_callee(f);
            let ret = self.rty(given)?;
            let u = self.temp(ret);
            let call = self.emit(Stmt::Assign(Place::local(u), Value::Call(g, out)));
            // the call alone, unless what it lends had to be made first
            if self.stmts.len() == start + 1 {
                return Ok(call);
            }
            let mut block = vec![];
            self.flush(start, &mut block);
            return Ok(self.emit(Stmt::Block(block)));
        }
        let parts = |fx: &mut Self, ts: &[Ty], offs: &[Option<Operand>]| -> Result<Vec<StmtId>> {
            let mut out = vec![];
            for (u, at) in ts.iter().zip(offs) {
                let Some(at) = at else { continue };
                let skip = if fx.is_dyn(u) {
                    fx.cx.plain(u)
                } else {
                    !fx.cleanup(u)?
                };
                if skip {
                    continue;
                }
                let start = fx.stmts.len();
                let value = match fx.dyn_part(x, at.clone(), u.clone())? {
                    PlaceL::Dyn(p, u) => fx.drop_dyn(p, &u)?,
                    PlaceL::Whole(q, u) => {
                        let g = fx.glue(&u)?;
                        Value::Call(g, vec![Arg::Mutable(q)])
                    }
                    _ => unreachable!("a part is dynamic or whole"),
                };
                let tmp = fx.temp(RTy::unit());
                fx.emit(Stmt::Assign(Place::local(tmp), value));
                fx.flush(start, &mut out);
            }
            Ok(out)
        };
        // The length selects the glue. The element record supplies its
        // stride and drop entry, including for zero-sized elements.
        if let Ty::Array { elem, len } = t {
            let (stride, _) = self.witness(elem)?;
            return self.array_loop(number(len)?, |fx, i| {
                let off = fx.temp(fx.cx.usize_rty());
                let step = fx.emit(Stmt::Assign(
                    Place::local(off),
                    Value::Prim(
                        Op::Mul,
                        Overflow::Proved,
                        Operand::Read(Place::local(i)),
                        stride,
                    ),
                ));
                let mut work = vec![step];
                work.extend(parts(
                    fx,
                    std::slice::from_ref(elem.as_ref()),
                    &[Some(Operand::Read(Place::local(off)))],
                )?);
                Ok(fx.emit(Stmt::Block(work)))
            });
        }
        let layout = self.layout(t)?;
        match t {
            Ty::Tuple { elems, .. } => {
                let stmts = parts(self, elems, &layout.fields)?;
                Ok(self.emit(Stmt::Block(stmts)))
            }
            Ty::Named { name, .. } if declared(&self.cx.p.structs, name).is_some() => {
                let fs: Vec<Ty> = self.cx.struct_fields(t)?.into_iter().map(|f| f.1).collect();
                let stmts = parts(self, &fs, &layout.fields)?;
                Ok(self.emit(Stmt::Block(stmts)))
            }
            // A union stores no tag, so no program can end one that may need
            // cleanup (`types.union`). Its type's record still has an entry.
            Ty::Named { name, .. } if declared(&self.cx.p.enums, name).is_some_and(|d| d.union) => {
                Ok(self.emit(Stmt::Block(vec![])))
            }
            Ty::Named { .. } => {
                let variants = self.cx.enum_variants(t)?;
                let start = self.stmts.len();
                let tag = self.dyn_tag(x, &layout);
                let mut head = vec![];
                self.flush(start, &mut head);
                let mut arms = vec![];
                for (vi, (_, ts)) in variants.iter().enumerate() {
                    let stmts = parts(self, ts, &layout.variants[vi])?;
                    arms.push((vi, self.emit(Stmt::Block(stmts))));
                }
                // The last arm is the `else` of a test of each other's tag.
                let mut chain = match arms.pop() {
                    Some((_, arm)) => arm,
                    None => self.emit(Stmt::Block(vec![])),
                };
                for (vi, arm) in arms.into_iter().rev() {
                    let is = self.temp(RTy::bool());
                    let test = self.emit(Stmt::Assign(
                        Place::local(is),
                        Value::Prim(
                            Op::Eq,
                            Overflow::Checked,
                            Operand::Read(Place::local(tag)),
                            layout.tag_value(vi),
                        ),
                    ));
                    let branch = self.emit(Stmt::If(Operand::Read(Place::local(is)), arm, chain));
                    chain = self.emit(Stmt::Block(vec![test, branch]));
                }
                head.push(chain);
                Ok(self.emit(Stmt::Block(head)))
            }
            _ => Err(unsupported("the drop of a value of this generic type")),
        }
    }

    /// A pointer as a byte pointer.
    fn byte_cast(&mut self, o: Operand) -> Operand {
        let bp = byte_ptr();
        let bid = self.type_id(bp);
        let tmp = self.temp(bp);
        self.emit(Stmt::Assign(Place::local(tmp), Value::PointerCast(o, bid)));
        Operand::Read(Place::local(tmp))
    }

    /// A valid byte pointer for a value of a logical type, which has no
    /// bytes: the address of a byte of the frame.
    fn no_bytes(&mut self) -> Operand {
        let u8t = RTy::int(8, false);
        let b = self.temp(u8t);
        let ptr = self.address_of(Place::local(b), u8t);
        self.byte_address(ptr)
    }

    /// The address of a concrete place as a byte pointer.
    pub(super) fn byte_address(&mut self, p: Place) -> Operand {
        let bp = byte_ptr();
        let bid = self.type_id(bp);
        let tmp = self.temp(bp);
        self.emit(Stmt::Assign(
            Place::local(tmp),
            Value::PointerCast(Operand::Read(p), bid),
        ));
        Operand::Read(Place::local(tmp))
    }

    /// A pointer of type `*rt` made from the byte pointer in `l`.
    pub(super) fn typed_pointer(&mut self, l: LocalId, rt: RTy) -> LocalId {
        let pt = RTy::ptr(rt);
        let pid = self.type_id(pt);
        let tmp = self.temp(pt);
        self.emit(Stmt::Assign(
            Place::local(tmp),
            Value::PointerCast(Operand::Read(Place::local(l)), pid),
        ));
        tmp
    }

    /// The value of the closed type `t` whose address is in `l`.
    fn at_address(&mut self, l: LocalId, t: &Ty) -> Result<Bind> {
        let rt = self.rty(t)?;
        if !rt.is_runtime() {
            return Ok(Bind::Erased(t.clone()));
        }
        let p = Place::local(self.typed_pointer(l, rt)).deref();
        Ok(Bind::Place(p, t.clone()))
    }

    /// `&p` for a concrete local place, as a typed pointer.
    fn address_of(&mut self, p: Place, rt: RTy) -> Place {
        let tmp = self.temp(RTy::ptr(rt));
        self.emit(Stmt::Assign(Place::local(tmp), Value::Address(p)));
        Place::local(tmp)
    }
}

/// A generic function at concrete type arguments, of the instance's own
/// signature: a call of its shared body. It stands where the function is
/// not called directly, as for its address.
pub(crate) fn lower_adapter(cx: &Cx<'_>, inst: &Instance, sig: &c::FnSig) -> Result<Lowered> {
    let s = bind(&sig.type_params, &inst.types)?;
    let evs = c::kernel::evidence_for(&sig.type_params, &inst.evidence);
    let closed = close_sig(cx, sig, &s, &evs);
    let mut fx = Fx::new(cx, s);
    fx.params = sig.type_params.clone();
    fx.evs = evs;
    let mut params = vec![];
    for (x, (mode, t)) in &closed.params {
        fx.param(x, *mode, t, &mut params)?;
    }
    let args = own_args(&sig.params);
    let sig = &shared_sig(cx, Some(std::borrow::Cow::Borrowed(sig)))?;
    let mut all = vec![];
    if let FnResult::Places { components } = &closed.ret {
        // An accessor: the shared body's pointers, typed at this instance's
        // types.
        let held = "$held";
        let callee = (&*inst.name, sig);
        fx.hold_shared_fn(held, callee, &inst.types, &inst.evidence, &args, &mut all)?;
        let whole = c::Place::Loc { x: held.into() };
        let places: Vec<_> = match components.len() {
            1 => vec![whole],
            n => (0..n)
                .map(|i| c::Place::Field {
                    p: Box::new(whole.clone()),
                    f: i.to_string(),
                })
                .collect(),
        };
        fx.return_places(&places, &mut all)?;
    } else {
        let value = fx.call_shared_fn(&inst.name, sig, &inst.types, &inst.evidence, &args, None)?;
        let r = fx.temp(result_rty(cx, &closed.ret)?);
        fx.emit(Stmt::Assign(Place::local(r), value));
        fx.emit(Stmt::Return(Operand::Read(Place::local(r))));
        fx.flush(0, &mut all);
    }
    let body = fx.emit(Stmt::Block(all));
    let result = fx.type_id(result_rty(cx, &closed.ret)?);
    Ok(fx.finish(
        instance_name(inst),
        crate::Linkage::Internal,
        params,
        result,
        Some(body),
    ))
}

/// The arguments that pass on each parameter as it came.
fn own_args(params: &[(String, (CMode, Ty))]) -> Vec<CArg> {
    let pass = |(x, (mode, _)): &(String, (CMode, Ty))| {
        let p = c::Place::Loc { x: x.clone() };
        match mode {
            CMode::Val => CArg::Val {
                o: c::Operand::Move { p },
            },
            CMode::Shr => CArg::Shr { p },
            CMode::Mut => CArg::Mut { p },
        }
    };
    params.iter().map(pass).collect()
}

/// An entry of a member table that no program point can call.
fn aborting_entry(cx: &Cx<'_>, name: String, r#trait: &str, sig: &c::FnSig) -> Result<Lowered> {
    let RTyKind::FnPtr(inputs, output) = &*thunk_abi(cx, r#trait, sig)? else {
        unreachable!()
    };
    let mut fx = Fx::new(cx, vec![]);
    // a lent tuple is passed part by part, as in the type of a pointer to it
    let mut parts = vec![];
    for &(mode, ty) in inputs {
        let mut pending = vec![(ty, true)];
        while let Some((ty, whole)) = pending.pop() {
            match &*ty {
                RTyKind::Tuple(all)
                    if mode != Mode::Value
                        && (whole || mode == Mode::Shared && !all.is_empty()) =>
                {
                    pending.extend(all.iter().rev().map(|t| (*t, false)));
                }
                _ if ty.is_runtime() => parts.push((mode, ty)),
                _ => {}
            }
        }
    }
    let params = (parts.into_iter().enumerate())
        .map(|(i, (mode, ty))| Param {
            local: fx.new_local(&format!("arg{i}"), ty),
            mode,
            limits: None,
            apart: true,
        })
        .collect();
    let result = fx.type_id(*output);
    let body = fx.emit(Stmt::Abort);
    Ok(fx.finish(name, crate::Linkage::Internal, params, result, Some(body)))
}

/// What stands in the tables of `trait` for a member no body calls.
pub(crate) fn lower_uncalled(
    cx: &Cx<'_>,
    inst: &Instance,
    r#trait: &str,
    member: &str,
) -> Result<Lowered> {
    let sig = member_sig(cx, r#trait, member)?;
    aborting_entry(cx, inst.name.to_string(), r#trait, &sig.1)
}

fn member_sig<'p>(cx: &Cx<'p>, r#trait: &str, member: &str) -> Result<&'p (c::Name, c::FnSig)> {
    runtime_members(cx, r#trait)?
        .into_iter()
        .find(|(name, _)| *name == member)
        .ok_or_else(|| unsupported("a member its trait does not declare"))
}

/// The entry of a member table: member `member` of `trait` at the concrete
/// type `inst.types[0]`, taking and giving values of type `Self` by address.
pub(crate) fn lower_thunk(
    cx: &Cx<'_>,
    inst: &Instance,
    r#trait: &str,
    member: &str,
) -> Result<Lowered> {
    let (m, sig) = member_sig(cx, r#trait, member)?;
    let s = trait_subst(cx, r#trait, &inst.types)?;
    // Tables have a fixed shape even for receivers that cannot call a
    // particular default. Do not instantiate its body (or its dictionaries)
    // when a closed receiver requirement has no implementation.
    let Some(evidence) = thunk_evidence(cx, inst, r#trait, member, &s)? else {
        let name = format!("{}<thunk>", instance_name(inst));
        return aborting_entry(cx, name, r#trait, sig);
    };
    if !sig.type_params.is_empty() {
        // One body for all of the member's own types can't borrow a `Merged`
        // of them, whose parts lie apart, so a function that calls the member
        // is specialized (`lends_dynamic_parts`) and never reads the entry.
        let own = &sig.type_params;
        let borrows_merged = |q: &(String, (CMode, Ty))| {
            q.1.0 != CMode::Val && cx.may_overlap(&q.1.1, &Subst::new(), &vec![], own)
        };
        if sig.params.iter().any(borrows_merged) {
            return aborting_entry(cx, format!("{}<thunk>", instance_name(inst)), r#trait, sig);
        }
        return lower_generic_thunk(cx, inst, r#trait, m, sig, evidence.into());
    }
    let (mut fx, closed) = thunk_fx(cx, inst, r#trait, sig, &s)?;
    let target = c::Target {
        callee: Callee::Member {
            r#trait: r#trait.into(),
            args: inst.types.to_vec().into(),
            m: (*m),
            indices: List::new(),
        },
        types: List::new(),
        indices: List::new(),
        evidence: evidence.into(),
    };
    let mut params = vec![fx.table_param(r#trait).1];
    for ((x, (mode, t)), (_, (_, ct))) in sig.params.iter().zip(&closed.params) {
        if !mentions_param(t) {
            fx.param(x, *mode, t, &mut params)?;
            continue;
        }
        let l = fx.new_local(x, byte_ptr());
        params.push(Param {
            local: l,
            mode: Mode::Value,
            limits: None,
            apart: true,
        });
        let bind = fx.at_address(l, ct)?;
        fx.names.insert(x.clone(), bind);
    }
    let FnResult::Owned { ty: ret } = &sig.ret else {
        return Err(unsupported(
            "a trait member that returns places, through a bound",
        ));
    };
    let value = fx
        .call(&target, &own_args(&sig.params))?
        .ok_or_else(|| unsupported("a runtime member implemented by a logical function"))?;
    let ret_rt = result_rty(cx, &closed.ret)?;
    let result = if mentions_param(ret) {
        let out = fx.new_local("out", byte_ptr());
        params.push(Param {
            local: out,
            mode: Mode::Value,
            limits: None,
            apart: true,
        });
        // `ret_rt` is runtime: a logical result is `()` (`result_rty`).
        let dst = fx.typed_pointer(out, ret_rt);
        fx.emit(Stmt::Assign(Place::local(dst).deref(), value));
        fx.emit(Stmt::Return(Operand::Unit));
        RTy::unit()
    } else {
        let r = fx.temp(ret_rt);
        fx.emit(Stmt::Assign(Place::local(r), value));
        fx.emit(Stmt::Return(Operand::Read(Place::local(r))));
        ret_rt
    };
    let all = (0..fx.stmts.len()).map(StmtId).collect();
    let body = fx.emit(Stmt::Block(all));
    let result = fx.type_id(result);
    let name = format!("{}<thunk>", instance_name(inst));
    Ok(fx.finish(name, crate::Linkage::Internal, params, result, Some(body)))
}

/// The types a trait's `Self` and parameters take at a member table's or a
/// member call's receiver and arguments, `ts` (receiver first).
/// The function lowering a thunk of `trait` at the instance's receiver and
/// arguments, `s`: over the trait's leading parameters, each with the
/// table's evidence (Erase.lean `lowerThunk`), and the member's signature
/// closed there.
fn thunk_fx<'a, 'p>(
    cx: &'a Cx<'p>,
    inst: &Instance,
    r#trait: &str,
    sig: &c::FnSig,
    s: &Subst,
) -> Result<(Fx<'a, 'p>, RuntimeSig)> {
    let lead = c::kernel::lead_at(trait_decl(cx, r#trait)?, vec![]);
    let evs = c::kernel::evidence_for(&lead, &inst.evidence);
    let mut fx = Fx::new(cx, s.clone());
    let closed = close_sig_ev_over(cx, sig, &lead, s, &evs, &[]);
    fx.params = lead;
    fx.evs = evs;
    Ok((fx, closed))
}

/// The evidence a member table's entry calls `member` with, for the
/// enclosing parameters: the table's own, the receiver's, then what the
/// member's default asks beyond the trait (`Kernel.memberBounds`). A table
/// is of a closed type and only its caller knows that the receiver meets
/// more, so what it meets it by is searched for here; `None` where nothing
/// meets a requirement, and then nothing can call the entry.
fn thunk_evidence(
    cx: &Cx<'_>,
    inst: &Instance,
    r#trait: &str,
    member: &str,
    s: &Subst,
) -> Result<Option<Vec<c::Ev>>> {
    let decl = trait_decl(cx, r#trait)?;
    let mut out = inst.evidence.to_vec();
    let lead = c::kernel::lead_at(decl, vec![]);
    let evs = c::kernel::evidence_for(&lead, &out);
    let Some(default) = c::kernel::lookup(&decl.defaults, member).and_then(|g| cx.signature(g))
    else {
        return Ok(Some(out));
    };
    let asked = default.type_params.iter().zip(&*inst.types);
    let beyond = asked.flat_map(|(q, u)| q.bounds.iter().map(move |b| (u, b)));
    for (u, b) in beyond.skip(out.len()) {
        let b = bound_at(cx, b, &lead, s, &evs, &[]);
        match cx
            .impls()
            .search_evidence(&mut c::kernel::TypesOnly, u, &b.r#trait, &b.args)
        {
            Some(e) => out.push(e),
            None if b.args.iter().any(mentions_param) => {
                return Err(unsupported(
                    "a default whose receiver's bound names its own type parameter",
                ));
            }
            None => return Ok(None),
        }
    }
    Ok(Some(out))
}

fn trait_subst(cx: &Cx<'_>, r#trait: &str, ts: &[Ty]) -> Result<Subst> {
    let decl = trait_decl(cx, r#trait)?;
    if ts.len() != 1 + decl.params.len() {
        return Err(unsupported("a trait at the wrong number of arguments"));
    }
    Ok(std::iter::once(c::Name::new("Self"))
        .chain(decl.params.iter().cloned())
        .zip(ts.iter().cloned())
        .collect())
}

/// The entry of a member table for a generic member: its own type
/// parameters stay parameters, given by records and tables as in a shared
/// body, and the implementation's function is called through its shared
/// body at the implementation's arguments and those parameters.
fn lower_generic_thunk(
    cx: &Cx<'_>,
    inst: &Instance,
    r#trait: &str,
    m: &str,
    sig: &c::FnSig,
    evidence: c::List<c::Ev>,
) -> Result<Lowered> {
    let s = trait_subst(cx, r#trait, &inst.types)?;
    let (mut fx, _) = thunk_fx(cx, inst, r#trait, sig, &s)?;
    let own: Vec<Ty> = sig
        .type_params
        .iter()
        .map(|p| Ty::Param { name: p.name })
        .collect();
    // the member's own type parameters meet their bounds by those bounds
    let own_ev = sig.type_params.iter().flat_map(c::kernel::bound_evs);
    // The table uses the member ABI. An override can spell a projected
    // argument or result concretely, so adapt its actual representation.
    let target = c::Target {
        callee: Callee::Member {
            r#trait: r#trait.into(),
            args: inst.types.to_vec().into(),
            m: m.into(),
            indices: List::new(),
        },
        types: own.into(),
        indices: List::new(),
        evidence: evidence.into_iter().chain(own_ev).collect(),
    };
    let Some((g, types, evidence, closed)) = fx.target(&target)? else {
        return Err(unsupported(
            "a runtime member implemented by a logical function",
        ));
    };
    let call = c::Target {
        callee: Callee::Fn { g: g.into() },
        types,
        indices: List::new(),
        evidence,
    };
    let mut params = vec![fx.table_param(r#trait).1];
    let bounds = |b: &c::Bound, fx: &Fx<'_, '_>| bound_at(cx, b, &fx.params, &s, &fx.evs, &[]);
    let (records, tables) = fx.witness_params(&sig.type_params, bounds, &mut params);
    let passed = Passed::new(&mut fx, sig, closed, params)?;
    fx.begin(passed.result(cx)?, records, tables);
    fx.load_witnesses(&sig.type_params);
    let name = format!("{}<thunk>", instance_name(inst));
    passed.on(fx, name, |fx, args, dest| {
        fx.call_shared(&call, args, dest)?
            .ok_or_else(|| unsupported("a call of a function that is not generic"))
    })
}

/// The entry of a member table that runs the shared body of `inst`'s
/// function, at any type: it finds the type arguments of the implementation
/// in the table ([`data::Given`]).
pub(crate) fn lower_entry(
    cx: &Cx<'_>,
    inst: &Instance,
    r#trait: &str,
    member: &str,
) -> Result<Lowered> {
    let g = &*inst.name;
    let (_, sig) = member_sig(cx, r#trait, member)?;
    let callee = shared_sig(cx, cx.signature(g))?;
    let mut fx = Fx::new(cx, vec![]);
    fx.scope = callee.type_params.clone();
    let lead = callee.type_params.len() - sig.type_params.len();
    let (given, own) = callee.type_params.split_at(lead);
    let (table, param) = fx.table_param(r#trait);
    let mut params = vec![param];
    let bounds = |b: &c::Bound, fx: &Fx<'_, '_>| own_bound(cx, b, &fx.scope);
    let (records, tables) = fx.witness_params(own, bounds, &mut params);
    let closed = RuntimeSig {
        params: callee.params.clone(),
        ret: callee.ret.clone(),
        intrinsic: None,
    };
    let passed = Passed::new(&mut fx, sig, closed, params)?;
    fx.begin(passed.result(cx)?, records, tables);
    let from = data::Given::of(cx, r#trait, member, g)?;
    fx.given_witnesses(table, from.field(cx, r#trait)?, given);
    fx.load_witnesses(&callee.type_params);
    let types: Vec<Ty> = (callee.type_params.iter())
        .map(|p| Ty::Param { name: p.name })
        .collect();
    let evidence: Vec<_> = (callee.type_params.iter())
        .flat_map(c::kernel::bound_evs)
        .collect();
    let name = format!("{}.{member}<{g}><entry>", r#trait);
    passed.on(fx, name, |fx, args, dest| {
        fx.call_shared_fn(g, &callee, &types, &evidence, args, dest)
    })
}

/// What a member's entry was called with, for a call of the function behind
/// it, whose type parameters stay parameters.
struct Passed {
    params: Vec<Param>,
    args: Vec<CArg>,
    binds: Vec<(String, Bind)>,
    /// Where a result that the member declares generic goes.
    out: Option<LocalId>,
    /// The result of that function.
    ret: Ty,
}

/// The record of each type parameter of an entry, and the tables of their
/// bounds.
type Witnesses = (FxMap<c::Name, LocalId>, Vec<TableSlot>);

impl Passed {
    /// `sig` is the member's signature and `closed` that of the function.
    /// The entry has the member's ABI, but an override can spell a projected
    /// argument or result concretely, so adapt its actual representation.
    fn new(
        fx: &mut Fx<'_, '_>,
        sig: &c::FnSig,
        closed: RuntimeSig,
        mut params: Vec<Param>,
    ) -> Result<Self> {
        let byte = |fx: &mut Fx<'_, '_>, x: &str, params: &mut Vec<Param>| {
            let local = fx.new_local(x, byte_ptr());
            params.push(Param {
                local,
                mode: Mode::Value,
                limits: None,
                apart: true,
            });
            local
        };
        let mut binds = vec![];
        for ((x, (mode, decl)), (_, (_, ct))) in sig.params.iter().zip(&closed.params) {
            if !mentions_param(decl) {
                fx.param(x, *mode, ct, &mut params)?;
                continue;
            }
            let l = byte(fx, x, &mut params);
            let bind = if mentions_param(ct) {
                Bind::Dyn(l, ct.clone())
            } else {
                fx.at_address(l, ct)?
            };
            binds.push((x.clone(), bind));
        }
        let (FnResult::Owned { ty: decl }, FnResult::Owned { ty: ret }) = (&sig.ret, closed.ret)
        else {
            return Err(unsupported(
                "a trait member that returns places, through a bound",
            ));
        };
        let out = mentions_param(decl).then(|| byte(fx, "out", &mut params));
        Ok(Self {
            params,
            args: own_args(&sig.params),
            binds,
            out,
            ret,
        })
    }

    fn result(&self, cx: &Cx<'_>) -> Result<RTy> {
        if self.out.is_some() {
            return Ok(RTy::unit());
        }
        let ty = self.ret.clone();
        result_rty(cx, &FnResult::Owned { ty })
    }

    /// Pass it on by `call`, given the arguments and where a dynamic result
    /// goes.
    fn on(
        self,
        mut fx: Fx<'_, '_>,
        name: String,
        call: impl FnOnce(&mut Fx<'_, '_>, &[CArg], Option<Operand>) -> Result<Value>,
    ) -> Result<Lowered> {
        let Shared { mark, result, .. } = *fx.sh();
        fx.names.extend(self.binds);
        let r = match self.out {
            Some(out) if !mentions_param(&self.ret) => {
                // A concrete result, written through the address it came with.
                let v = call(&mut fx, &self.args, None)?;
                let dst = fx.typed_pointer(out, fx.rty(&self.ret)?);
                fx.emit(Stmt::Assign(Place::local(dst).deref(), v));
                None
            }
            Some(out) => {
                let v = call(&mut fx, &self.args, Some(Operand::Read(Place::local(out))))?;
                let u = fx.temp(RTy::unit());
                fx.emit(Stmt::Assign(Place::local(u), v));
                None
            }
            None => {
                let v = call(&mut fx, &self.args, None)?;
                let r = fx.temp(result);
                fx.emit(Stmt::Assign(Place::local(r), v));
                Some(r)
            }
        };
        fx.emit(Stmt::SlotRelease(Operand::Read(Place::local(mark))));
        fx.emit(Stmt::Return(match r {
            Some(r) => Operand::Read(Place::local(r)),
            None => Operand::Unit,
        }));
        let mut all = fx.sh().prologue.clone();
        fx.flush(0, &mut all);
        let body = fx.emit(Stmt::Block(all));
        let result = fx.type_id(result);
        let linkage = crate::Linkage::Internal;
        Ok(fx.finish(name, linkage, self.params, result, Some(body)))
    }
}

/// The parameters and the start of an entry.
impl Fx<'_, '_> {
    /// The table that an entry was read from comes first (`thunk_abi`).
    fn table_param(&mut self, r#trait: &str) -> (LocalId, Param) {
        let local = self.new_local("table", RTy::ptr(RTy::table(r#trait)));
        let param = Param {
            local,
            mode: Mode::Value,
            limits: None,
            apart: true,
        };
        (local, param)
    }

    /// The member's own type parameters follow it: their records, then the
    /// tables of their bounds, each bound as `at` gives it.
    fn witness_params(
        &mut self,
        own: &[c::TyParam],
        at: impl Fn(&c::Bound, &Self) -> c::Bound,
        params: &mut Vec<Param>,
    ) -> Witnesses {
        let mut param = |local| {
            params.push(Param {
                local,
                mode: Mode::Value,
                limits: None,
                apart: true,
            });
        };
        let mut records = FxMap::default();
        let mut tables = vec![];
        for p in own {
            let r = self.new_local(&format!("{}.record", p.name), byte_ptr());
            param(r);
            records.insert(p.name, r);
        }
        for p in own {
            for b in bound_refs(self.cx, p) {
                let family = &b.r#trait;
                let table = RTy::ptr(RTy::table(family));
                let local = self.new_local(&format!("{}.{family}", p.name), table);
                param(local);
                tables.push(TableSlot {
                    param: p.name.to_string(),
                    bound: at(&b, self),
                    local,
                });
            }
        }
        (records, tables)
    }

    /// Start the body of an entry.
    fn begin(&mut self, result: RTy, records: FxMap<c::Name, LocalId>, tables: Vec<TableSlot>) {
        let mark = self.new_local("mark", self.cx.usize_rty());
        self.shared = Some(Shared {
            params: FxMap::default(),
            records,
            built: vec![],
            tables,
            given: vec![],
            out: None,
            mark,
            prologue: vec![],
            prologue_ids: HashSet::new(),
            layouts: vec![],
            spares: vec![],
            result,
        });
        self.entry(Stmt::Assign(Place::local(mark), Value::SlotMark));
    }

    fn load_witnesses(&mut self, params: &[c::TyParam]) {
        for p in params {
            let record = self.sh().records[&p.name];
            self.load_witness(&p.name, record);
        }
    }

    /// Read the records of the type parameters `given`, and the tables of
    /// their bounds, from the block at this field of the member table
    /// ([`data::block`]).
    fn given_witnesses(&mut self, table: LocalId, field: usize, given: &[c::TyParam]) {
        let bounds: Vec<_> = (given.iter())
            .flat_map(|p| {
                let bounds = bound_refs(self.cx, p).into_iter();
                bounds.map(|b| (&p.name, own_bound(self.cx, &b, &self.scope)))
            })
            .collect();
        let words = given.len() + bounds.len();
        if words == 0 {
            return;
        }
        let block = self.entry_read(Place::local(table).deref().field(field), byte_ptr());
        let block = self.entry_cast(block, RTy::array(byte_ptr(), words as u64));
        let mut at = 0;
        let mut next = |fx: &mut Self| {
            let word = Place::local(block).deref().element(Index::Literal(at));
            at += 1;
            fx.entry_read(word, byte_ptr())
        };
        for p in given {
            let Operand::Read(record) = next(self) else {
                unreachable!("a temporary")
            };
            let Root::Local(record) = record.root else {
                unreachable!("a temporary")
            };
            self.sh().records.insert(p.name, record);
        }
        for (param, bound) in bounds {
            let word = next(self);
            let local = self.entry_cast(word, RTy::table(&bound.r#trait));
            let param = *param;
            self.sh().tables.push(TableSlot {
                param: param.to_string(),
                bound,
                local,
            });
        }
    }

    /// A byte pointer as one to a `pointee`, in a temporary set on entry.
    fn entry_cast(&mut self, v: Operand, pointee: RTy) -> LocalId {
        let rt = RTy::ptr(pointee);
        let ty = self.type_id(rt);
        let local = self.temp(rt);
        self.entry(Stmt::Assign(Place::local(local), Value::PointerCast(v, ty)));
        local
    }
}

/// The type of a record's drop entry: `fn(record: *u8, value: *u8)`.
fn record_drop_abi() -> RTy {
    RTy::fn_ptr(
        vec![
            (crate::Mode::Value, byte_ptr()),
            (crate::Mode::Value, byte_ptr()),
        ],
        RTy::unit(),
    )
}

fn is_const(t: &Ty) -> bool {
    matches!(t, Ty::Const { .. })
}

/// The type parameters `t`'s declaration gives its arguments, with their
/// bounds: a struct's or an enum's; none for a tuple.
fn decl_params<'a>(cx: &Cx<'a>, t: &Ty) -> &'a [c::TyParam] {
    let Ty::Named { name, .. } = t else {
        return &[];
    };
    match (declared(&cx.p.structs, name), declared(&cx.p.enums, name)) {
        (Some(d), _) => &d.type_params,
        (None, Some(d)) => &d.type_params,
        (None, None) => &[],
    }
}

/// The name of the shared glue of the constructor of the struct, enum or
/// tuple type `t`, and the type with each argument a type parameter: the
/// constructor's own for a struct or an enum, `T0`, `T1`, .. for a tuple. A
/// const argument stays as it is, and is part of the name: a shared body is
/// not given one.
fn open_ctor(cx: &Cx<'_>, t: &Ty) -> Result<(String, Ty, InstanceKey)> {
    match t {
        Ty::Named { name, args, .. } => {
            if declared(&cx.p.structs, name).is_none() && declared(&cx.p.enums, name).is_none() {
                return Err(unsupported("a named type that is not a struct or an enum"));
            }
            let mut consts = vec![];
            let mut open = vec![];
            for (p, u) in decl_params(cx, t).iter().zip(args) {
                if let Ty::Const { arg } = u {
                    consts.push(number(arg)?);
                }
                open.push(if is_const(u) { u.clone() } else { p.arg() });
            }
            let shown: Vec<String> = consts.iter().map(u64::to_string).collect();
            let of = match shown.is_empty() {
                true => name.to_string(),
                false => format!("{name}<{}>", shown.join(", ")),
            };
            Ok((
                format!("{}<{of}>", super::super::SHARED_GLUE),
                Ty::Named {
                    name: *name,
                    args: open.into(),
                    indices: List::new(),
                    evidence: Default::default(),
                },
                InstanceKey::SharedNamedGlue(name.as_str().into(), consts),
            ))
        }
        Ty::Array { len, .. } => {
            let n = number(len)?;
            let open = Ty::Array {
                elem: Box::new(Ty::Param { name: "T".into() }),
                len: len.clone(),
            };
            Ok((
                format!("{}<array {n}>", super::super::SHARED_GLUE),
                open,
                InstanceKey::SharedArrayGlue(n),
            ))
        }
        Ty::Tuple { elems, .. } => {
            let open = Ty::Tuple {
                elems: (0..elems.len())
                    .map(|i| Ty::Param {
                        name: format!("T{i}").into(),
                    })
                    .collect(),
                proofs: List::new(),
            };
            Ok((
                format!("{}<tuple {}>", super::super::SHARED_GLUE, elems.len()),
                open,
                InstanceKey::SharedTupleGlue(elems.len()),
            ))
        }
        _ => Err(unsupported("the drop of a value of this generic type")),
    }
}

/// The shared glue of a constructor, `fn(record: *u8, value: *u8)`: the
/// drop entry of the records made in a shared body for its dynamic types
/// (issues/witness-table-dictionaries.md, R1). Its type parameters' records
/// are the record's arguments.
pub(crate) fn lower_shared_glue(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let [t] = &*inst.types else {
        return Err(unsupported("shared glue of other than one type"));
    };
    let names: Vec<c::Name> = match t {
        Ty::Array { elem, .. } => match elem.as_ref() {
            Ty::Param { name } => vec![*name],
            _ => unreachable!("an open array"),
        },
        Ty::Named { args, .. } | Ty::Tuple { elems: args, .. } => args
            .iter()
            .filter(|a| !is_const(a))
            .map(|a| match a {
                Ty::Param { name } => *name,
                _ => unreachable!("an open constructor"),
            })
            .collect(),
        _ => return Err(unsupported("shared glue of this type")),
    };
    let mut fx = Fx::new(cx, vec![]);
    let record = fx.new_local("record", byte_ptr());
    let x = fx.new_local("x", byte_ptr());
    let params = [record, x]
        .into_iter()
        .map(|local| Param {
            local,
            mode: Mode::Value,
            limits: None,
            apart: true,
        })
        .collect();
    let mark = fx.new_local("mark", cx.usize_rty());
    fx.shared = Some(Shared {
        params: FxMap::default(),
        records: FxMap::default(),
        built: vec![],
        tables: vec![],
        given: vec![],
        out: None,
        mark,
        prologue: vec![],
        prologue_ids: HashSet::new(),
        layouts: vec![],
        spares: vec![],
        result: RTy::unit(),
    });
    fx.entry(Stmt::Assign(Place::local(mark), Value::SlotMark));
    let n = names.len();
    let bounds: Vec<(c::Name, c::Bound)> = decl_params(cx, t)
        .iter()
        .flat_map(|p| bound_refs(cx, p).into_iter().map(|b| (p.name, b)))
        .collect();
    let total = n + bounds.len();
    let rp = fx.temp(RTy::ptr(RTy::record(total)));
    let pid = fx.type_id(RTy::ptr(RTy::record(total)));
    fx.entry(Stmt::Assign(
        Place::local(rp),
        Value::PointerCast(Operand::Read(Place::local(record)), pid),
    ));
    for (i, p) in names.iter().enumerate() {
        let r = fx.new_local(&format!("{p}.record"), byte_ptr());
        fx.entry(Stmt::Assign(
            Place::local(r),
            Value::Use(Operand::Read(
                Place::local(rp)
                    .deref()
                    .field(RECORD)
                    .element(Index::Literal(i as u64)),
            )),
        ));
        fx.sh().records.insert(*p, r);
        fx.load_witness(p, r);
    }
    // The member tables of the declared bounds, after the records.
    for (j, (p, b)) in bounds.iter().enumerate() {
        let tp = RTy::ptr(RTy::table(&b.r#trait));
        let tid = fx.type_id(tp);
        let l = fx.new_local(&format!("{p}.{}", b.r#trait), tp);
        let at = fx.entry_read(
            Place::local(rp)
                .deref()
                .field(RECORD)
                .element(Index::Literal((n + j) as u64)),
            byte_ptr(),
        );
        fx.entry(Stmt::Assign(Place::local(l), Value::PointerCast(at, tid)));
        fx.sh().tables.push(TableSlot {
            param: p.to_string(),
            bound: b.clone(),
            local: l,
        });
    }
    let work = fx.glue_dyn(x, t)?;
    let release = fx.emit(Stmt::SlotRelease(Operand::Read(Place::local(mark))));
    let ret = fx.emit(Stmt::Return(Operand::Unit));
    let mut all = fx.sh().prologue.clone();
    all.extend([work, release, ret]);
    let body = fx.emit(Stmt::Block(all));
    let result = fx.type_id(RTy::unit());
    Ok(fx.finish(
        inst.name.to_string(),
        crate::Linkage::Internal,
        params,
        result,
        Some(body),
    ))
}

/// A shared call builds a record even for an argument that the callee
/// only moves. Dynamic arrays with cleanup lack an entry in record_drop_dyn.
/// Follow exactly the child records that record() builds. Specialize the
/// caller so it can pass the concrete drop entry, including for nested arrays.
fn needs_array_drop(cx: &Cx<'_>, ty: &Ty) -> bool {
    match ty {
        Ty::Array { .. } => mentions_param(ty) && !cx.plain(ty),
        Ty::Tuple { elems, .. } | Ty::Named { args: elems, .. } => {
            elems.iter().any(|part| needs_array_drop(cx, part))
        }
        _ => false,
    }
}

impl<'p> Fx<'_, 'p> {
    /// The trait's default for a member, if a call at a receiver given at
    /// run time runs its shared body whichever type that is: no
    /// implementation names another function.
    fn common_default(&mut self, r#trait: &str, m: &str) -> Result<Option<&'p str>> {
        if self.shared.is_none() || self.cx.entries == super::super::Entries::All {
            return Ok(None);
        }
        let Some(g) = c::kernel::lookup(&trait_decl(self.cx, r#trait)?.defaults, m) else {
            return Ok(None);
        };
        let member = (Name::new(r#trait), Name::new(m));
        if !self.defaults.contains(&member) {
            self.defaults.push(member);
        }
        let primitive = self.read_sig(g).is_none_or(|sig| sig.intrinsic.is_some());
        let common = !primitive && !self.cx.overridden().contains(&member);
        Ok((common && !self.cx.forced(g)).then_some(g))
    }

    /// Whether this body has or can name the table of every bound that a
    /// call at `types` passes ([`Self::table_of`]).
    fn can_pass(&self, sig: &SharedSig, types: &[Ty], evs: &[c::Ev]) -> bool {
        let Ok(s) = bind(&sig.type_params, types) else {
            return false;
        };
        let es = c::kernel::evidence_for(&sig.type_params, evs);
        sig.type_params.iter().zip(types).all(|(p, t)| {
            bound_refs(self.cx, p).iter().all(|b| {
                let b = bound_at(self.cx, b, &sig.type_params, &s, &es, &self.scope);
                match t {
                    Ty::Param { name } => self.bound_table(name, &b.r#trait, &b.args).is_some(),
                    _ => !mentions_param(t) && !b.args.iter().any(mentions_param),
                }
            })
        })
    }
}

/// Whether a call at `types`, with the evidence `evs` for the bounds of
/// `params`, needs a table beyond those the caller receives. Prefer
/// specialization for such calls. An opened witness can still need a
/// temporary table after specialization. None if the types do not fit.
fn needs_new_table(
    cx: &Cx<'_>,
    params: &[c::TyParam],
    types: &[Ty],
    mut outer: Subst,
    evs: &[c::Ev],
) -> Option<bool> {
    outer.extend(bind(params, types).ok()?);
    if types.iter().any(|ty| needs_array_drop(cx, ty)) {
        return Some(true);
    }
    let evs = c::kernel::evidence_for(params, evs);
    Some(params.iter().zip(types).any(|(p, u)| {
        if matches!(u, Ty::Param { .. }) {
            // A parameter supplies its declared tables. A named impl on
            // that same parameter needs a new table, just like W<T>.
            let mine = c::kernel::lookup(&evs, p.name.as_str())
                .cloned()
                .unwrap_or_default();
            return bound_refs(cx, p)
                .iter()
                .any(|b| matches!(cx.brought_ev(p, &mine, b), Some(c::Ev::Impl { .. })));
        }
        bound_refs(cx, p).iter().any(|b| {
            mentions_param(u)
                || bound_at(cx, b, params, &outer, &evs, &[])
                    .args
                    .iter()
                    .any(mentions_param)
        })
    }))
}

/// Whether a call lends a tuple of places (`values.place.tuple`) whose type
/// depends on a type parameter: its arguments at `parts` are such tuples. The
/// places lie apart, and the shared ABI passes a dynamic parameter as the one
/// address where its value starts.
fn lends_dynamic_parts(cx: &Cx<'_>, target: Option<&c::Target>, parts: &[usize]) -> bool {
    let Some(target) = target else {
        // a pointer's own type is not looked up here
        return true;
    };
    let params = || {
        let close = |types: &[Ty]| {
            types
                .iter()
                .map(|t| cx.close(t, &vec![]))
                .collect::<Vec<_>>()
        };
        let types = close(&target.types);
        let (sig, subst) = match &target.callee {
            Callee::Fn { g } => {
                let sig = cx.signature(g)?;
                let subst = bind(&sig.type_params, &types).ok()?;
                (sig, subst)
            }
            Callee::Member {
                r#trait, args, m, ..
            } => {
                let args = close(args);
                if matches!(args.first(), Some(Ty::Param { .. })) {
                    let members = runtime_members(cx, r#trait).ok()?;
                    let (_, sig) = members.into_iter().find(|(n, _)| n == m)?;
                    let mut subst = trait_subst(cx, r#trait, &args).ok()?;
                    subst.extend(bind(&sig.type_params, &types).ok()?);
                    let close = |i: &usize| Some(cx.close(&sig.params.get(*i)?.1.1, &subst));
                    return Some(parts.iter().filter_map(close).collect::<Vec<_>>());
                }
                let (g, types, _) =
                    member_fn(cx, r#trait, &args, m, types.into(), target.evidence.clone()).ok()?;
                let sig = cx.signature(&g)?;
                let subst = bind(&sig.type_params, &types).ok()?;
                (sig, subst)
            }
        };
        let close = |i: &usize| Some(cx.close(&sig.params.get(*i)?.1.1, &subst));
        Some(parts.iter().filter_map(close).collect())
    };
    params().is_some_and(|types| types.iter().any(mentions_param))
}

/// The calls of `Drop` functions that ending a value of type `t` makes in a
/// shared body: of its type's own, or else of those of its parts
/// (`Erase.dropTargets`). A value whose type mentions no type parameter is
/// ended by its own concrete glue, which imposes nothing.
fn drop_targets(cx: &Cx<'_>, t: &Ty, out: &mut Vec<c::Target>) {
    if !mentions_param(t) {
        return;
    }
    let t = cx.close(t, &vec![]);
    if cx.plain(&t) {
        return;
    }
    let mut parts = |ts: &[Ty]| ts.iter().for_each(|u| drop_targets(cx, u, out));
    match &t {
        Ty::Named { args, evidence, .. } => {
            if let Some(f) = cx.drop_fn(&t) {
                // a `drop` that asks or gives runs only where it is called
                let free = cx.signature(f).is_some_and(|sig| {
                    let s = bind(&sig.type_params, args);
                    s.is_ok_and(|s| {
                        super::drops_freely(&close_sig(cx, &sig, &s, &vec![])).is_some()
                    })
                });
                if !free {
                    return;
                }
                out.push(c::Target {
                    callee: Callee::Fn { g: f.into() },
                    types: args.clone(),
                    indices: List::new(),
                    evidence: evidence.0.clone(),
                });
                return;
            }
            for (_, u) in cx.struct_fields(&t).unwrap_or_default() {
                parts(&[u]);
            }
            for (_, us) in cx.enum_variants(&t).unwrap_or_default() {
                parts(&us);
            }
        }
        Ty::Array { elem, .. } => parts(std::slice::from_ref(elem)),
        Ty::Any { body, .. } => parts(std::slice::from_ref(body)),
        Ty::Tuple { elems, .. } => parts(elems),
        _ => {}
    }
}

/// A generic body either requires its concrete ABI directly, or can
/// share only if every dynamic callee it needs can share too. Concrete
/// calls go through the ordinary instance and impose no such constraint.
#[derive(Default)]
struct Requirement {
    concrete: bool,
    /// The dynamic callees whose signatures decided this, also where the
    /// answer is to be concrete.
    callees: Vec<String>,
}

impl Requirement {
    fn concrete() -> Self {
        Self {
            concrete: true,
            callees: vec![],
        }
    }
}

fn requirement(cx: &Cx<'_>, name: &str) -> Option<Requirement> {
    let sig = cx.signature(name)?;
    // Size and alignment do not determine a type key. Propagate the
    // need for concrete types up calls with open arguments, as for
    // other operations without a shared implementation.
    if matches!(
        sig.intrinsic,
        Some(c::Intrinsic::Mem {
            op: c::MemOp::SameType | c::MemOp::CoerceRef | c::MemOp::CoerceMut,
        })
    ) {
        return Some(Requirement::concrete());
    }
    if sig.type_params.is_empty() || sig.intrinsic.is_some() {
        return None;
    }
    // What a type's `drop` asks and gives is known only at the type, so a
    // function that ends values of any type is specialized.
    let ends = |p: &c::TyParam| {
        let drop = c::kernel::drop_trait(cx.p);
        drop.is_some_and(|d| p.bounds.iter().any(|b| b.r#trait == d.name))
    };
    // A generic view can receive a descriptor or a sized place, and a single
    // size and alignment cannot encode both conventions.
    if sig.type_params.iter().any(|p| ends(p) || p.byte_extent) {
        return Some(Requirement::concrete());
    }
    // The shared table ABI only has entries for owned results. Even
    // forwarding a table needs a representable entry for every accessor.
    if sig.type_params.iter().any(|p| {
        bound_tables(cx, p).iter().any(|family| {
            runtime_members(cx, family).is_ok_and(|members| {
                members
                    .iter()
                    .any(|(_, member)| matches!(member.ret, FnResult::Places { .. }))
            })
        })
    }) {
        return Some(Requirement::concrete());
    }
    // A slice carries an element address and a length. The shared
    // ABI for a dynamic parameter carries just a byte address, and
    // cannot project a slice with a dynamic element stride. Propagate
    // this constraint through aggregates too. For example, a handle
    // containing a slice still carries the descriptor by value.
    if sig.params.iter().any(|(_, (_, ty))| {
        super::super::ty::any_component(
            ty,
            &|part| matches!(part, Ty::Slice { elem } if mentions_param(elem)),
        )
    }) {
        return Some(Requirement::concrete());
    }
    // A shared adapter expects pointers, not descriptors by value.
    if let FnResult::Places { components } = &sig.ret
        && components
            .iter()
            .any(|(_, t)| cx.descriptor(t).unwrap_or(true))
    {
        return Some(Requirement::concrete());
    }
    // Foreign code gives no type records (`foreign.callback.generic`).
    if sig.c_abi {
        return Some(Requirement::concrete());
    }
    // Closed witnesses must have static tables in all profiles, and a
    // shared body is not given a const parameter's number. Until partial
    // specialization is available, specialize the entire instance.
    if (sig.type_params.iter()).any(|p| p.r#const || sig.closed.iter().any(|x| *x == p.name)) {
        return Some(Requirement::concrete());
    }
    use proverb_core::generics::instances::InstanceUse;
    // The built-in tuple scope's body is in no table.
    let uses = match (cx.body_slot(name), cx.fn_id(name)) {
        (Some(slot), _) => cx.p.bodies.uses(slot),
        // An external declaration has no body to share.
        (None, Some(_)) => return Some(Requirement::concrete()),
        (None, None) => match cx.body(name) {
            Some(body) => c::Uses::Of(body),
            None => return Some(Requirement::concrete()),
        },
    };
    let mut targets = vec![];
    let mut concrete = false;
    uses.visit(|request| match request {
        InstanceUse::Call(target) => targets.push(target),
        // A function pointer carries no type records. Its address must
        // name the adapter for the actual type arguments at this site.
        InstanceUse::Address(_, types) => concrete |= types.iter().any(mentions_param),
        InstanceUse::Lends(target, parts) => {
            concrete |= lends_dynamic_parts(cx, target, &parts);
        }
        // What the pointer points to takes its arguments as its own types
        // say. A shared body knows only an address for them.
        InstanceUse::Pointer(local, declared) => {
            let params = sig.params.iter().filter(|(x, _)| Some(x.as_str()) == local);
            let mut types = params.map(|(_, (_, t))| t).chain(declared).peekable();
            // the type of a borrowed place is not written
            concrete |= types.peek().is_none() || types.any(mentions_param);
        }
        InstanceUse::TraitValue(..) => {}
    });
    // No program is built with a value of a type that asks for no alignment.
    // A shared body need not lay out what it points to.
    let mut ended = vec![];
    let mut see = |t: &Ty| {
        // A constructor record includes the tables its drop glue reads
        // on entry. Specialize if one must be built from a blanket.
        concrete |= cx.is_misaligned(t)
            || super::super::ty::any_component(t, &|part| {
                let Ty::Named { args, evidence, .. } = part else {
                    return false;
                };
                !evidence.0.is_empty()
                    && args.iter().any(mentions_param)
                    && needs_new_table(cx, decl_params(cx, part), args, vec![], &evidence.0)
                        == Some(true)
            });
        drop_targets(cx, t, &mut ended);
    };
    sig.signature_types().for_each(&mut see);
    match (&uses, cx.body_slot(name)) {
        (c::Uses::Of(body), _) => body.written_types(&mut see),
        (c::Uses::Saved(_), Some(slot)) => cx.p.bodies.written_types(slot, &mut see),
        (c::Uses::Saved(_), None) => {}
    }
    if concrete {
        return Some(Requirement::concrete());
    }
    targets.extend(&ended);
    let mut needs = Requirement::default();
    let close =
        |types: &[Ty]| -> c::List<Ty> { types.iter().map(|t| cx.close(t, &vec![])).collect() };
    for target in targets {
        let types = close(&target.types);
        let (g, types, evidence) = match &target.callee {
            Callee::Fn { g } => (*g, types, target.evidence.clone()),
            Callee::Member {
                r#trait, args, m, ..
            } => {
                let args = close(args);
                match args.first() {
                    // through the receiver's table: the member's own type
                    // parameters
                    Some(Ty::Param { .. }) => {
                        if matches!(target.evidence.first(), Some(c::Ev::Impl { .. })) {
                            needs.concrete = true;
                            continue;
                        }
                        let new_table = || {
                            let members = runtime_members(cx, r#trait).ok()?;
                            let (_, sig) = members.into_iter().find(|(n, _)| n == m)?;
                            let outer = trait_subst(cx, r#trait, &args).ok()?;
                            let own = target.own_evidence(&sig.type_params);
                            // the table's entry takes the address of one tuple
                            Some(
                                cx.lends_apart_in(outer.clone(), sig, &types, own)
                                    || needs_new_table(cx, &sig.type_params, &types, outer, own)?,
                            )
                        };
                        needs.concrete |= new_table() == Some(true);
                        continue;
                    }
                    // A shared body has tables for its type parameters' bounds
                    // only, not for the bounds an associated type of one
                    // declares: a member call at such a receiver needs the
                    // instance's concrete type.
                    Some(recv) if mentions_param(recv) => return Some(Requirement::concrete()),
                    _ => match member_fn(cx, r#trait, &args, m, types, target.evidence.clone()) {
                        Ok(called) => called,
                        Err(_) => continue,
                    },
                }
            }
        };
        if types.iter().any(mentions_param) {
            // an atomic step is one machine operation at a known type and
            // order
            needs.concrete |= cx
                .signature(&g)
                .is_some_and(|sig| matches!(sig.intrinsic, Some(c::Intrinsic::Atomic { .. })));
            let record = cx
                .signature(&g)
                .and_then(|sig| needs_new_table(cx, &sig.type_params, &types, vec![], &evidence));
            needs.concrete |= record == Some(true);
            needs.callees.push(g.to_string());
        }
    }
    (needs.concrete || !needs.callees.is_empty()).then_some(needs)
}

/// Nested tuples of places, without the proofs that their types take.
fn grouped(places: c::Grouped<'_, Bind>) -> Bind {
    match places {
        c::Grouped::Leaf(place) => place,
        c::Grouped::Node { parts, .. } => {
            let parts: Vec<_> = parts.into_iter().map(grouped).collect();
            let elems = parts.iter().map(|b| b.ty().clone()).collect();
            Bind::Group(parts, Ty::tuple(elems))
        }
    }
}
