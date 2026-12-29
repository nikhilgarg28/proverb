//! Shared bodies of generic functions, their adapters and the thunks of
//! member tables (issues/witness-table-dictionaries.md, build notes 3-5).
//!
//! A type is *dynamic* when it mentions a type parameter of the shared body.
//! The shared ABI of a generic function takes, before its own parameters, a
//! size and an alignment (`u64`) per type parameter and a member-table
//! pointer per bound, in declaration order; a parameter of dynamic type, by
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

use super::super::ty::number;
use super::super::{
    RECORD_DROP_NONE, Table, bound_at, bound_refs, bound_tables, own_bound, runtime_members,
    trait_decl,
};
use super::*;
use std::collections::HashSet;
use std::rc::Rc;

mod constraints;
pub(crate) use constraints::Constraints;

/// Choose the shared ABI in the callee's declaration scope. Both
/// callers and definitions must see the same fixed projections before
/// deciding which arguments and results travel by address.
fn shared_sig(cx: &Cx<'_>, sig: Option<std::borrow::Cow<'_, c::FnSig>>) -> Result<c::FnSig> {
    let sig =
        sig.ok_or_else(|| unsupported("a call of a function the program does not declare"))?;
    Ok(close_sig_in(cx, &sig, &Subst::new(), &sig.type_params))
}

/// Each open snapshots the package's static addresses at that program
/// point. Nested opens can still use earlier witnesses.
pub(super) struct Opened {
    name: String,
    record: LocalId,
    tables: Vec<(String, LocalId)>,
}

// A checked loan establishes equality of the ordered parts. Only
// the count per element survives in a descriptor (Run.regroup).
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
                _ => match self.payload(&t) {
                    Some((_, field)) => t = field,
                    None => break,
                },
            }
        }
        Ok(factors)
    }

    fn payload(&self, t: &Ty) -> Option<(String, Ty)> {
        let Ty::Named { name, .. } = t else {
            return None;
        };
        let i = declared(&self.0.p.structs, name)?.coerce_field?;
        self.0.struct_fields(t).ok()?.into_iter().nth(i)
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
            fields.push(
                self.operand(o)?
                    .ok_or_else(|| unsupported("a trait value"))?,
            );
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
                fields.push(self.table_of(&bound, &u, e)?);
            }
        }
        Ok(Some(Value::Struct(self.type_id(rt).0, fields)))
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
            self.opened.push(Opened {
                name: name.clone(),
                record,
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
    records: FxMap<String, LocalId>,
    /// The records made on entry for dynamic types that are not a type
    /// parameter, as byte pointers.
    built: Vec<(Ty, Operand)>,
    tables: Vec<TableSlot>,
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
    /// Whether each dynamic type asked about so far is one pointer.
    pointers: Vec<(Ty, Flag)>,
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
    /// When and how an enum has no tag ([`crate::Program::nullable`]).
    nullable: Option<Nullable>,
    tag_bits: u32,
    tag_values: Vec<u64>,
}

impl Layout {
    fn tag_value(&self, v: usize) -> Operand {
        let n = self.tag_values.get(v).copied().unwrap_or(v as u64);
        match self.tag_bits {
            32 => Operand::U32(n as u32),
            bits => Operand::Integer {
                bits,
                signed: false,
                value: crate::IntegerValue::Unsigned(u128::from(n)),
            },
        }
    }
}

/// A `bool` known when a body runs; none for one that is false whatever the
/// type arguments are.
type Flag = Option<Operand>;

/// An enum that is one pointer and has no tag at some type arguments.
#[derive(Clone)]
struct Nullable {
    /// Whether it is, at this body's.
    holds: Operand,
    /// If so, the variant stored as the null pointer, and the other.
    null: Operand,
    other: Operand,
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

/// The function-pointer type of a member-table entry: the shared ABI of the
/// trait member's signature, its receiver `Self` the one dynamic type.
pub(crate) fn thunk_abi(cx: &Cx<'_>, sig: &c::FnSig) -> Result<RTy> {
    // A generic member's entry takes its own type parameters as a shared
    // body does: their records, then their bounds' member tables.
    let mut ps = vec![];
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

    /// Whether `t` is dynamic in the body being lowered.
    pub(super) fn is_dyn(&self, t: &Ty) -> bool {
        self.shared.is_some() && mentions_param(t)
    }

    /// A statement run on entry.
    fn entry(&mut self, s: Stmt) -> StmtId {
        let id = self.emit(s);
        let sh = self.sh();
        sh.prologue.push(id);
        sh.prologue_ids.insert(id.0);
        id
    }

    /// A statement inside one run on entry.
    fn entry_child(&mut self, s: Stmt) -> StmtId {
        let id = self.emit(s);
        self.sh().prologue_ids.insert(id.0);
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

    /// `a` where `size` is `n`, and false elsewhere.
    fn when_size(&mut self, size: Operand, n: Operand, a: Operand) -> Operand {
        let is = self.temp(RTy::bool());
        self.entry(Stmt::Assign(
            Place::local(is),
            Value::Prim(Op::Eq, Overflow::Checked, size, n),
        ));
        self.select(
            Operand::Read(Place::local(is)),
            a,
            Operand::Bool(false),
            RTy::bool(),
        )
    }

    /// `a` or `b`.
    fn either(&mut self, a: Flag, b: Flag) -> Flag {
        match (a, b) {
            (Some(a), Some(b)) => Some(self.select(a, Operand::Bool(true), b, RTy::bool())),
            (a, b) => a.or(b),
        }
    }

    /// Whether a value of the type is one pointer and nothing else
    /// ([`crate::Program::is_pointer`]).
    fn pointer(&mut self, t: &Ty) -> Result<Flag> {
        if !self.is_dyn(t) {
            let rt = self.rty(t)?;
            return Ok(rt
                .is_runtime()
                .then(|| Operand::IsPointer(self.type_id(rt))));
        }
        if let Some((_, f)) = self.sh().pointers.iter().find(|(u, _)| u == t) {
            return Ok(f.clone());
        }
        let f = match t {
            Ty::Param { .. } => {
                let r = self.record(t)?;
                let at = self.entry_record(r).field(3);
                Some(self.entry_read(at, RTy::bool()))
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
                Some(self.entry_read(Place::local(table).deref().field(at + 3), RTy::bool()))
            }
            Ty::Ptr { .. } => Some(Operand::Bool(true)),
            Ty::Tuple { elems, .. } => self.sole_pointer(elems, |fx| fx.size(t))?,
            Ty::Named { name, .. } if declared(&self.cx.p.structs, name).is_some() => {
                let word = u64::from(self.cx.target.pointer_width.bits() / 8);
                if self.cx.declared_align(t).is_some_and(|n| n > word) {
                    None
                } else {
                    let fields = self.cx.struct_fields(t)?;
                    let fields: Vec<Ty> = fields.into_iter().map(|f| f.1).collect();
                    self.sole_pointer(&fields, |fx| fx.size(t))?
                }
            }
            _ => None,
        };
        self.sh().pointers.push((t.clone(), f.clone()));
        Ok(f)
    }

    fn size(&mut self, t: &Ty) -> Result<Operand> {
        Ok(self.witness(t)?.0)
    }

    /// Whether fields of these types, of this size together, are one
    /// pointer and nothing else: one of them is, and the others have no
    /// bytes.
    fn sole_pointer(
        &mut self,
        ts: &[Ty],
        size: impl FnOnce(&mut Self) -> Result<Operand>,
    ) -> Result<Flag> {
        let mut any = None;
        let mut runtime = 0;
        for t in ts {
            if self.has_form(t)? {
                runtime += 1;
                let f = self.pointer(t)?;
                any = self.either(any, f);
            }
        }
        match any {
            Some(any) if runtime > 1 => {
                let size = size(self)?;
                let word = self.type_id(byte_ptr());
                Ok(Some(self.when_size(size, Operand::SizeOf(word), any)))
            }
            any => Ok(any),
        }
    }

    /// Whether a value of the type has a runtime form, whatever its size.
    fn has_form(&self, t: &Ty) -> Result<bool> {
        Ok(self.is_dyn(t) || self.rty(t)?.is_runtime())
    }

    /// When an enum with these payloads, of these sizes, has no tag.
    fn nullable(&mut self, variants: &[Vec<Ty>], sizes: &[Operand]) -> Result<Option<Nullable>> {
        let ([a, b], [a_size, b_size]) = (variants, sizes) else {
            return Ok(None);
        };
        // one payload has no bytes and the other is one pointer
        type Payload<'a> = (&'a [Ty], &'a Operand);
        let empty_beside = |fx: &mut Self, empty: Payload, other: Payload| -> Result<Flag> {
            let (ts, size) = empty;
            let Some(pointer) = fx.sole_pointer(other.0, |_| Ok(other.1.clone()))? else {
                return Ok(None);
            };
            for t in ts {
                if fx.has_form(t)? {
                    let zero = fx.cx.usize_const(0);
                    return Ok(Some(fx.when_size(size.clone(), zero, pointer)));
                }
            }
            Ok(Some(pointer))
        };
        let first = empty_beside(self, (a, a_size), (b, b_size))?;
        let second = empty_beside(self, (b, b_size), (a, a_size))?;
        let u32t = RTy::int(32, false);
        let (zero, one) = (Operand::U32(0), Operand::U32(1));
        let (null, other) = match (&first, &second) {
            (None, None) => return Ok(None),
            (Some(_), None) => (zero, one),
            (None, Some(_)) => (one, zero),
            (Some(f), Some(_)) => (
                self.select(f.clone(), zero.clone(), one.clone(), u32t),
                self.select(f.clone(), one, zero, u32t),
            ),
        };
        let holds = self.either(first, second).expect("one of them");
        Ok(Some(Nullable { holds, null, other }))
    }

    /// The size and alignment of a type: constants for a concrete one.
    pub(super) fn witness(&mut self, t: &Ty) -> Result<(Operand, Operand)> {
        if let Ty::Param { name } = t {
            return self
                .sh()
                .params
                .get(name)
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
            if let Some((_, l)) = self.sh().layouts.iter().find(|(u, _)| u == t) {
                return Ok((l.size.clone(), l.align.clone()));
            }
            // From the member table of the bound, read once on entry.
            let (table, at) = self.assoc_entry(p, r#trait, &args[1..], name)?;
            let entry = Place::local(table).deref();
            let size = self.entry_u64(Value::Use(Operand::Read(entry.clone().field(at))));
            let align = self.entry_u64(Value::Use(Operand::Read(entry.field(at + 1))));
            let l = Layout {
                size: size.clone(),
                align: align.clone(),
                fields: vec![],
                variants: vec![],
                nullable: None,
                tag_bits: 32,
                tag_values: vec![],
            };
            self.sh().layouts.push((t.clone(), Rc::new(l)));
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
    /// size, its alignment, the drop entry of its record and whether it is
    /// one pointer.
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
            + 4 * trait_decl(self.cx, r#trait)?
                .assocs
                .iter()
                .position(|a| a == name)
                .ok_or_else(|| unsupported("an associated type its trait does not declare"))?;
        Ok((table, at))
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
            size,
            align,
            fields,
            variants: vec![],
            nullable: None,
            tag_bits: 32,
            tag_values: vec![],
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

    /// A union type (`types.union`): an enum that stores no tag.
    fn is_union(&self, t: &Ty) -> bool {
        matches!(t, Ty::Named { name, .. }
            if declared(&self.cx.p.enums, name).is_some_and(|d| d.union))
    }

    /// The layout of a dynamic pointer, struct, tuple or enum, computed on entry once.
    fn layout(&mut self, t: &Ty) -> Result<Rc<Layout>> {
        if let Some((_, l)) = self.sh().layouts.iter().find(|(u, _)| u == t) {
            return Ok(l.clone());
        }
        let l = match t {
            // The pointee varies, but a pointer always occupies a word.
            Ty::Ptr { .. } => {
                let id = self.type_id(byte_ptr());
                Layout {
                    size: Operand::SizeOf(id),
                    align: Operand::AlignOf(id),
                    fields: vec![],
                    variants: vec![],
                    nullable: None,
                    tag_bits: 32,
                    tag_values: vec![],
                }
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
                Layout {
                    size,
                    align,
                    fields: vec![],
                    variants: vec![],
                    nullable: None,
                    tag_bits: 32,
                    tag_values: vec![],
                }
            }
            Ty::Tuple { elems, .. } => self.tuple_layout(elems)?,
            Ty::Named { name, .. } if declared(&self.cx.p.structs, name).is_some() => {
                let fields: Vec<Ty> = self.cx.struct_fields(t)?.into_iter().map(|f| f.1).collect();
                let l = self.tuple_layout(&fields)?;
                match self.cx.declared_align(t) {
                    Some(n) => self.raised(l, n),
                    None => l,
                }
            }
            Ty::Named { name, .. } if declared(&self.cx.p.enums, name).is_some() => {
                let types: Vec<Vec<Ty>> =
                    self.cx.enum_variants(t)?.into_iter().map(|v| v.1).collect();
                let mut payloads = vec![];
                for ts in &types {
                    payloads.push(self.tuple_layout(ts)?);
                }
                let mut union_size = self.cx.usize_const(0);
                let mut union_align = self.cx.usize_const(1);
                for p in &payloads {
                    union_size = self.max(union_size, p.size.clone());
                    union_align = self.max(union_align, p.align.clone());
                }
                if self.is_union(t) {
                    // A union stores no tag (`types.union`): its payloads
                    // start at 0.
                    let size = self.align_up(union_size, union_align.clone());
                    let l = Rc::new(Layout {
                        size,
                        align: union_align,
                        fields: vec![],
                        variants: payloads.into_iter().map(|p| p.fields).collect(),
                        nullable: None,
                        tag_bits: 32,
                        tag_values: vec![],
                    });
                    self.sh().layouts.push((t.clone(), l.clone()));
                    return Ok(l);
                }
                let decl = declared(&self.cx.p.enums, name).expect("enum");
                let tag_bits = match decl.tag {
                    Some(Ty::Int { width, .. }) => width,
                    _ => 32,
                };
                let tag_values = decl.tag_values.clone();
                let tag_bytes = self.cx.usize_const(u64::from(tag_bits / 8));
                let tag_alignment = self
                    .cx
                    .usize_const(u64::from(self.cx.p.scalar_align.int(tag_bits)));
                let start = self.align_up(tag_bytes.clone(), union_align.clone());
                let align = self.max(tag_alignment.clone(), union_align);
                let end = self.add(start.clone(), union_size.clone());
                let filled = self.align_up(end, align.clone());
                // With no payload bytes the enum is its tag.
                let empty = self.temp(RTy::bool());
                self.entry(Stmt::Assign(
                    Place::local(empty),
                    Value::Prim(
                        Op::Eq,
                        Overflow::Checked,
                        union_size,
                        self.cx.usize_const(0),
                    ),
                ));
                let size = self.temp(self.cx.usize_rty());
                let al = self.temp(self.cx.usize_rty());
                let tag_size =
                    self.entry_child(Stmt::Assign(Place::local(size), Value::Use(tag_bytes)));
                let tag_align =
                    self.entry_child(Stmt::Assign(Place::local(al), Value::Use(tag_alignment)));
                let yes = self.entry_child(Stmt::Block(vec![tag_size, tag_align]));
                let full_size =
                    self.entry_child(Stmt::Assign(Place::local(size), Value::Use(filled)));
                let full_align =
                    self.entry_child(Stmt::Assign(Place::local(al), Value::Use(align)));
                let no = self.entry_child(Stmt::Block(vec![full_size, full_align]));
                self.entry(Stmt::If(Operand::Read(Place::local(empty)), yes, no));
                let mut size = Operand::Read(Place::local(size));
                let mut align = Operand::Read(Place::local(al));
                let mut start = start;
                let sizes: Vec<_> = payloads.iter().map(|p| p.size.clone()).collect();
                let nullable = if tag_values.is_empty() {
                    self.nullable(&types, &sizes)?
                } else {
                    None
                };
                if let Some(n) = &nullable {
                    let id = self.type_id(byte_ptr());
                    size = self.select_word(&n.holds, Operand::SizeOf(id), size);
                    align = self.select_word(&n.holds, Operand::AlignOf(id), align);
                    start = self.select_word(&n.holds, self.cx.usize_const(0), start);
                }
                let mut variants = vec![];
                for p in payloads {
                    let mut offs = vec![];
                    for f in p.fields {
                        offs.push(f.map(|off| self.add(off, start.clone())));
                    }
                    variants.push(offs);
                }
                Layout {
                    size,
                    align,
                    fields: vec![],
                    variants,
                    nullable,
                    tag_bits,
                    tag_values,
                }
            }
            _ => return Err(unsupported("a value of this generic type in a shared body")),
        };
        let l = Rc::new(l);
        self.sh().layouts.push((t.clone(), l.clone()));
        Ok(l)
    }

    /// A slot for a dynamic local, made on entry.
    pub(super) fn dyn_slot(&mut self, x: &str, t: &Ty) -> Result<LocalId> {
        let (size, align) = self.witness(t)?;
        let l = self.new_local(x, byte_ptr());
        self.entry(Stmt::Assign(Place::local(l), Value::Slot(size, align)));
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
            _ => Err(unsupported("an argument with no runtime value")),
        }
    }

    /// A `Ptr<T>` argument at a type parameter `T`, as a byte pointer
    /// (`Erase.ptrArg`). In a shared body a `Ptr<T>` is a value of a generic
    /// type like any other, so it lives behind the address of its bytes:
    /// this reads the pointer out.
    fn ptr_arg(&mut self, t: &Ty, a: &CArg) -> Result<Operand> {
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
            return self.one_arg(
                &Ty::Ptr {
                    target: Box::new(t.clone()),
                },
                a,
            );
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
        let concrete = Concrete(self.cx);
        let (op, n) = count_change(
            concrete.factors(source_elem)?,
            concrete.factors(elem.clone())?,
        )
        .ok_or_else(|| unsupported("incompatible structural part counts"))?;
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
                // a union stores no tag (`types.union`)
                if !self.is_union(t) {
                    self.write_tag(l, &layout, vi as u32);
                }
                // the operands are the run-time components' (`core.syntax.rvalues`)
                let runtime = (variants[vi].1.iter().enumerate()).filter(|(_, t)| !t.is_logical());
                for ((j, ft), o) in runtime.zip(fields) {
                    if let Some(at) = layout.variants[vi][j].clone() {
                        self.write_part(l, at, ft, o)?;
                    }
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
    fn declared_arg(
        &mut self,
        mode: CMode,
        decl: &Ty,
        t: &Ty,
        a: &CArg,
        out: &mut Vec<Arg>,
    ) -> Result<()> {
        if !mentions_param(decl) {
            return self.arg(mode, t, a, out);
        }
        if mentions_param(t) {
            return self.shared_arg(mode, t, a, out);
        }
        let rt = self.rty(t)?;
        if !rt.is_runtime() {
            let b = self.no_bytes();
            out.push(Arg::Value(b));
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
                _ => return Err(unsupported("lending a place that is not whole")),
            },
            _ => return Err(unsupported("a tuple of places of a generic type")),
        };
        let ptr = self.address_of(place, rt);
        let b = self.byte_address(ptr);
        out.push(Arg::Value(b));
        Ok(())
    }

    /// The member table of `trait` at `u` for a call: a type parameter's
    /// from its bound; a concrete type's static.
    fn table_of(&mut self, b: &c::Bound, u: &Ty, e: Option<c::Ev>) -> Result<Operand> {
        match u {
            Ty::Param { name } => {
                let table = self
                    .bound_table(name, &b.r#trait, &b.args)
                    .ok_or_else(|| unsupported("a bound the caller does not have"))?;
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
        mut args: Vec<Arg>,
        call: impl FnOnce(Vec<Arg>) -> Value,
    ) -> Result<Value> {
        let (FnResult::Owned { ty: decl }, FnResult::Owned { ty }) = (decl, ret) else {
            return Ok(call(args));
        };
        if !mentions_param(decl) {
            return Ok(call(args));
        }
        if mentions_param(ty) {
            args.push(Arg::Value(dest.ok_or_else(|| {
                unsupported("a generic result with nowhere to go")
            })?));
            return Ok(call(args));
        }
        // A concrete result written through its address.
        let rt = self.rty(ty)?;
        let r = self.temp(rt);
        let ptr = self.address_of(Place::local(r), rt);
        let a = self.byte_address(ptr);
        args.push(Arg::Value(a));
        let u = self.temp(RTy::unit());
        self.emit(Stmt::Assign(Place::local(u), call(args)));
        Ok(Value::Use(Operand::Read(Place::local(r))))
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
                let Some(Ty::Param { name }) = targs.first() else {
                    return Ok(None);
                };
                if self.shared.is_none() && !types.is_empty() {
                    return Err(unsupported("a trait value"));
                }
                let table = self
                    .bound_table(name, r#trait, &targs[1..])
                    .ok_or_else(|| unsupported("a member call through a bound not declared"))?;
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
                // The member's own type arguments: records, then tables.
                let mut out = vec![];
                for u in &types {
                    let r = self.record(u)?;
                    out.push(Arg::Value(r));
                }
                for (p, u) in decl.type_params.iter().zip(&types) {
                    let mine = c::kernel::lookup(&es, p.name.as_str())
                        .cloned()
                        .unwrap_or_default();
                    for b in &bound_refs(self.cx, p) {
                        let e = self.cx.brought_ev(p, &mine, b);
                        let b = bound_at(self.cx, b, &decl.type_params, &s, &es, &self.scope);
                        let t = self.table_of(&b, u, e)?;
                        out.push(Arg::Value(t));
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
                if self.shared.is_none() {
                    return Err(unsupported("a trait value"));
                }
                let sig = &shared_sig(self.cx, self.read_sig(g))?;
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
                    if matches!(op, c::MemOp::Load | c::MemOp::Take | c::MemOp::Store) {
                        let subst = bind(&sig.type_params, &types)?;
                        let closed = close_sig_in(self.cx, sig, &subst, &self.scope);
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
                    let closed = close_sig_in(self.cx, sig, &subst, &self.scope);
                    return self.mem_dyn(op, &types, &closed.ret, args, dest).map(Some);
                }
                if sig.intrinsic.is_some() {
                    return Err(unsupported("a primitive operation at a type parameter"));
                }
                let evs: Vec<c::Ev> = f.evidence.iter().map(|e| self.close_evidence(e)).collect();
                let (closed, out) = self.shared_fn_args(sig, &types, &evs, args)?;
                let id = self.shared_callee(g);
                self.shared_result(&sig.ret, &closed.ret, dest, out, |args| {
                    Value::Call(id, args)
                })
                .map(Some)
            }
        }
    }

    /// The signature of a scope's `enter`. Where the scope is a type
    /// parameter a shared body keeps, no implementation is chosen yet: it
    /// is the one the trait declares, as for any member called through a
    /// bound ([`Self::call_shared`]).
    pub(super) fn enter_sig(&mut self, f: &c::Target) -> Result<Option<c::FnSig>> {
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
        sig: &c::FnSig,
        types: &[Ty],
        evs: &[c::Ev],
        args: &[CArg],
    ) -> Result<(c::FnSig, Vec<Arg>)> {
        let s = bind(&sig.type_params, types)?;
        let es = c::kernel::evidence_for(&sig.type_params, evs);
        let closed = close_sig_ev(self.cx, sig, &s, &es, &self.scope);
        let mut out = vec![];
        for t in types {
            let r = self.record(t)?;
            out.push(Arg::Value(r));
        }
        for (p, t) in sig.type_params.iter().zip(types) {
            let mine = c::kernel::lookup(&es, p.name.as_str())
                .cloned()
                .unwrap_or_default();
            for b in &bound_refs(self.cx, p) {
                let e = self.cx.brought_ev(p, &mine, b);
                let b = bound_at(self.cx, b, &sig.type_params, &s, &es, &self.scope);
                let table = self.table_of(&b, t, e)?;
                out.push(Arg::Value(table));
            }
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
        if self.shared.is_none() {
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
        let FnResult::Places { components: decl } = &sig.ret else {
            return Err(unsupported("a hold of a call that yields no place"));
        };
        let evs: Vec<c::Ev> = f.evidence.iter().map(|e| self.close_evidence(e)).collect();
        let (closed, call_args) = self.shared_fn_args(sig, &types, &evs, args)?;
        let FnResult::Places { components } = &closed.ret else {
            unreachable!("closing keeps a result's form")
        };
        let rt = shared_places_rty(self.cx, decl)?;
        let r = self.temp(rt);
        let id = self.shared_callee(g);
        self.emit(Stmt::Assign(Place::local(r), Value::Call(id, call_args)));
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
        Ok(true)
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

    /// Frees the slots a shared body made on entry; nothing elsewhere.
    pub(super) fn release_slots(&mut self) {
        if let Some(sh) = &self.shared {
            let mark = sh.mark;
            self.emit(Stmt::SlotRelease(Operand::Read(Place::local(mark))));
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

    /// The start of the dynamic enum at the address in `l`, where its tag is.
    fn tag_place(&mut self, l: LocalId, bits: u32) -> Place {
        let tag = self.offset(l, self.cx.usize_const(0), RTy::int(bits, false));
        Place::local(tag).deref()
    }

    /// The same as the pointer that the enum is where it has no tag.
    fn pointer_place(&mut self, l: LocalId) -> Place {
        let pointer = self.offset(l, self.cx.usize_const(0), byte_ptr());
        Place::local(pointer).deref()
    }

    /// `if c { yes } else { no }`, neither of them in the block around it.
    fn branch(&mut self, c: Operand, yes: Stmt, no: Stmt) -> StmtId {
        let (yes, no) = (self.emit(yes), self.emit(no));
        self.branch_arms.extend([yes.0, no.0]);
        self.emit(Stmt::If(c, yes, no))
    }

    /// The variant of the dynamic enum whose address is in `l`, read into a
    /// temporary: its tag or, where it has none, whether it is the null
    /// pointer.
    fn dyn_tag(&mut self, l: LocalId, layout: &Layout) -> LocalId {
        let tag = self.tag_place(l, layout.tag_bits);
        let v = self.temp(RTy::int(layout.tag_bits, false));
        let set = |o| Stmt::Assign(Place::local(v), Value::Use(o));
        let Some(n) = &layout.nullable else {
            self.emit(set(Operand::Read(tag)));
            return v;
        };
        let pointer = self.pointer_place(l);
        let is_null = self.temp(RTy::bool());
        let test = self.emit(Stmt::Assign(
            Place::local(is_null),
            Value::IsNull(Operand::Read(pointer)),
        ));
        let which = self.branch(
            Operand::Read(Place::local(is_null)),
            set(n.null.clone()),
            set(n.other.clone()),
        );
        self.branch_arms.extend([test.0, which.0]);
        self.branch(
            n.holds.clone(),
            Stmt::Block(vec![test, which]),
            set(Operand::Read(tag)),
        );
        v
    }

    /// Say that the dynamic enum whose address is in `l` holds variant `v`,
    /// whose payload is written after: by its tag or, where it has none, by
    /// the null pointer, which the payload of the other variant replaces.
    fn write_tag(&mut self, l: LocalId, layout: &Layout, v: u32) {
        let tag = self.tag_place(l, layout.tag_bits);
        let v = Value::Use(layout.tag_value(v as usize));
        let Some(n) = &layout.nullable else {
            self.emit(Stmt::Assign(tag, v));
            return;
        };
        let pointer = self.pointer_place(l);
        self.branch(
            n.holds.clone(),
            Stmt::Assign(pointer, Value::NullPtr),
            Stmt::Assign(tag, v),
        );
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
        });
        records.insert(p.name.clone(), r);
    }
    for p in &sig.type_params {
        for b in bound_refs(fx.cx, p) {
            let l = fx.new_local(
                &format!("{}.{}", p.name, b.r#trait),
                RTy::ptr(RTy::table(&b.r#trait)),
            );
            params.push(Param {
                local: l,
                mode: Mode::Value,
                limits: None,
            });
            tables.push(TableSlot {
                param: p.name.clone(),
                bound: own_bound(cx, &b, &fx.scope),
                local: l,
            });
        }
    }
    let mut dyn_params = vec![];
    for (x, (mode, t)) in &sig.params {
        if mentions_param(t) {
            let l = fx.new_local(x, byte_ptr());
            params.push(Param {
                local: l,
                mode: Mode::Value,
                limits: None,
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
        out,
        mark,
        prologue: vec![],
        prologue_ids: HashSet::new(),
        layouts: vec![],
        pointers: vec![],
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

    /// The record of `t` in a shared body, as a byte pointer, made on
    /// entry once: a type parameter's own; a concrete type's static; else
    /// one made in the frame from the layout of `t` and the records of its
    /// type arguments.
    pub(super) fn record(&mut self, t: &Ty) -> Result<Operand> {
        if let Ty::Param { name } = t {
            let l = *self
                .sh()
                .records
                .get(name)
                .ok_or_else(|| unsupported("a type parameter of another function"))?;
            return Ok(Operand::Read(Place::local(l)));
        }
        if let Some((_, o)) = self.sh().built.iter().find(|(u, _)| u == t) {
            return Ok(o.clone());
        }
        let o = if !self.is_dyn(t) {
            let k = self.table_slot(Table::Record, t, None);
            let table = self.data_place(super::Data::Table(k));
            self.entry_byte_cast(Value::Address(table), RTy::record(0))
        } else {
            let (size, align) = self.witness(t)?;
            // a const argument has no record: the glue is of its number
            let args: Vec<Ty> = match t {
                Ty::Named { args, .. } => args.iter().filter(|u| !is_const(u)).cloned().collect(),
                Ty::Tuple { elems, .. } => elems.clone(),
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
                .map(|p| p.name.clone())
                .zip(args.iter().cloned())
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
                    recs.push(self.entry_table(&b, u, e)?);
                }
            }
            let drop = self.record_drop_dyn(t)?;
            let pointer = self.pointer(t)?.unwrap_or(Operand::Bool(false));
            let n = recs.len();
            let rec = self.temp(RTy::record(n));
            let at = |i| Place::local(rec).field(i);
            self.entry(Stmt::Assign(at(0), Value::Use(size)));
            self.entry(Stmt::Assign(at(1), Value::Use(align)));
            self.entry(Stmt::Assign(at(2), Value::Use(drop)));
            self.entry(Stmt::Assign(at(3), Value::Use(pointer)));
            if n > 0 {
                self.entry(Stmt::Assign(at(4), Value::Array(recs)));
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
            Ty::Named { .. } | Ty::Tuple { .. } => {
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
            let g = self.shared_callee(f);
            let u = self.temp(RTy::unit());
            return Ok(self.emit(Stmt::Assign(Place::local(u), Value::Call(g, out))));
        }
        let layout = self.layout(t)?;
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

    /// `&p` for a concrete local place, as a typed pointer.
    fn address_of(&mut self, p: Place, rt: RTy) -> Place {
        let tmp = self.temp(RTy::ptr(rt));
        self.emit(Stmt::Assign(Place::local(tmp), Value::Address(p)));
        Place::local(tmp)
    }
}

/// A generic function at concrete type arguments, compiled as a call of its
/// shared body: the witnesses of its type arguments, the member tables of
/// its bounds and the addresses of its arguments of generic type.
pub(crate) fn lower_adapter(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let sig = &shared_sig(cx, cx.signature(&inst.name))?;
    let s = bind(&sig.type_params, &inst.types)?;
    let evs = c::kernel::evidence_for(&sig.type_params, &inst.evidence);
    let closed = close_sig(cx, sig, &s, &evs);
    let mut fx = Fx::new(cx, s.clone());
    fx.params = sig.type_params.clone();
    fx.evs = evs.clone();
    let mut params = vec![];
    for (x, (mode, t)) in &closed.params {
        fx.param(x, *mode, t, &mut params)?;
    }
    let mut args = vec![];
    // lent tuples passed whole: each copied into a tuple of its own and,
    // where lent `&mut`, copied back after the call
    let mut put_back = vec![];
    for t in &*inst.types {
        let r = fx.static_record(t);
        args.push(Arg::Value(r));
    }
    for (p, t) in sig.type_params.iter().zip(&*inst.types) {
        let mine = c::kernel::lookup(&evs, p.name.as_str())
            .cloned()
            .unwrap_or_default();
        for b in &bound_refs(cx, p) {
            let e = cx.brought_ev(p, &mine, b);
            let b = bound_at(cx, b, &sig.type_params, &s, &evs, &[]);
            let a = fx.table_address(&b, t, e);
            args.push(Arg::Value(a));
        }
    }
    for ((x, (mode, t)), (_, (_, ct))) in sig.params.iter().zip(&closed.params) {
        if !mentions_param(t) {
            fx.param_arg(x, *mode, &mut args)?;
            continue;
        }
        let a = match fx.names.get(x) {
            Some(Bind::Place(p, _)) => {
                let (p, rt) = (p.clone(), fx.rty(ct)?);
                let ptr = fx.address_of(p, rt);
                fx.byte_address(ptr)
            }
            Some(Bind::Erased(_)) => fx.no_bytes(),
            Some(Bind::Group(bs, t)) => {
                let (bs, t) = (bs.clone(), t.clone());
                let Some(Operand::Read(p)) = fx.read_group(&bs, &t)? else {
                    return Err(unsupported("a borrowed tuple without storage"));
                };
                if *mode == CMode::Mut {
                    put_back.extend(group_leaves(&bs, &p));
                }
                let ptr = fx.address_of(p, fx.rty(ct)?);
                fx.byte_address(ptr)
            }
            // A lent tuple arrives one place per component; the shared body
            // takes the address of one tuple (`shared`).
            Some(Bind::Split(parts, _)) => {
                let parts = parts.clone();
                let rt = fx.rty(ct)?;
                let RTyKind::Tuple(rts) = &*rt else {
                    return Err(unsupported("a lent tuple of a generic type, shared"));
                };
                let rts = rts.clone();
                let whole = fx.temp(rt);
                let mut copied = vec![];
                for (i, part) in parts.iter().enumerate() {
                    let Some(part) = part else { continue };
                    let field = Place::local(whole).then(Proj::Field(runtime_position(&rts, i)));
                    fx.emit(Stmt::Assign(
                        field.clone(),
                        Value::Use(Operand::Read(part.clone())),
                    ));
                    copied.push((part.clone(), field));
                }
                if *mode == CMode::Mut {
                    put_back.extend(copied);
                }
                let ptr = fx.address_of(Place::local(whole), rt);
                fx.byte_address(ptr)
            }
            _ => return Err(unsupported("a lent tuple of a generic type, shared")),
        };
        args.push(Arg::Value(a));
    }
    let result_rt = result_rty(cx, &closed.ret)?;
    let callee = fx.shared_callee(&inst.name);
    let ret_value = match (&sig.ret, &closed.ret) {
        (FnResult::Places { components: decl }, FnResult::Places { components }) => {
            // An accessor: the shared body's pointers, typed at this
            // instance's types.
            let r = fx.temp(shared_places_rty(cx, decl)?);
            fx.emit(Stmt::Assign(Place::local(r), Value::Call(callee, args)));
            let mut ptrs = vec![];
            for y in fx.yielded(r, decl, components)? {
                match y {
                    Yielded::Typed(p) => ptrs.push(p),
                    Yielded::Erased => {}
                    Yielded::Dyn(_) => unreachable!("an adapter's types are concrete"),
                }
            }
            fx.yield_pointers(&ptrs)
        }
        (FnResult::Places { .. }, FnResult::Owned { .. }) => {
            unreachable!("closing keeps a result's form")
        }
        (FnResult::Owned { ty: ret }, _) => {
            if mentions_param(ret) && !fx.rty(ret_closed(&closed))?.is_runtime() {
                args.push(Arg::Value(fx.no_bytes()));
                let unit = fx.temp(RTy::unit());
                fx.emit(Stmt::Assign(Place::local(unit), Value::Call(callee, args)));
                Operand::Unit
            } else if mentions_param(ret) {
                let r = fx.temp(result_rt);
                let ptr = fx.address_of(Place::local(r), result_rt);
                let a = fx.byte_address(ptr);
                args.push(Arg::Value(a));
                let unit = fx.temp(RTy::unit());
                fx.emit(Stmt::Assign(Place::local(unit), Value::Call(callee, args)));
                Operand::Read(Place::local(r))
            } else {
                let r = fx.temp(result_rt);
                fx.emit(Stmt::Assign(Place::local(r), Value::Call(callee, args)));
                Operand::Read(Place::local(r))
            }
        }
    };
    for (part, field) in put_back {
        fx.emit(Stmt::Assign(part, Value::Use(Operand::Read(field))));
    }
    fx.emit(Stmt::Return(ret_value));
    let all = (0..fx.stmts.len()).map(StmtId).collect();
    let body = fx.emit(Stmt::Block(all));
    let result = fx.type_id(result_rt);
    Ok(fx.finish(
        instance_name(inst),
        crate::Linkage::Internal,
        params,
        result,
        Some(body),
    ))
}

impl Fx<'_, '_> {
    /// The arguments that pass on parameter `x` of a concrete type as it came.
    fn param_arg(&mut self, x: &str, mode: CMode, out: &mut Vec<Arg>) -> Result<()> {
        let lend = |p: Place| match mode {
            CMode::Val => Arg::Value(Operand::Read(p)),
            CMode::Shr => Arg::Shared(p),
            CMode::Mut => Arg::Mutable(p),
        };
        match self.names.get(x) {
            Some(Bind::Place(p, _)) => out.push(lend(p.clone())),
            Some(b @ Bind::Group(..)) => self.lend_places(mode, b.as_place(), out)?,
            Some(Bind::Split(parts, _)) => out.extend(parts.iter().flatten().cloned().map(lend)),
            Some(Bind::Erased(_)) => {}
            _ => return Err(unsupported("a parameter not bound")),
        }
        Ok(())
    }
}

/// An entry of a member table that no program point can call.
fn aborting_entry(cx: &Cx<'_>, name: String, sig: &c::FnSig) -> Result<Lowered> {
    let RTyKind::FnPtr(inputs, output) = &*thunk_abi(cx, sig)? else {
        unreachable!()
    };
    let mut fx = Fx::new(cx, vec![]);
    let params = inputs
        .iter()
        .enumerate()
        .map(|(i, &(mode, ty))| Param {
            local: fx.new_local(&format!("arg{i}"), ty),
            mode,
            limits: None,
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
    aborting_entry(cx, inst.name.to_string(), &sig.1)
}

fn member_sig<'p>(cx: &Cx<'p>, r#trait: &str, member: &str) -> Result<&'p (String, c::FnSig)> {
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
        return aborting_entry(cx, format!("{}<thunk>", instance_name(inst)), sig);
    };
    if !sig.type_params.is_empty() {
        return lower_generic_thunk(cx, inst, r#trait, m, sig, evidence);
    }
    let (mut fx, closed) = thunk_fx(cx, inst, r#trait, sig, &s)?;
    let target = c::Target {
        callee: Callee::Member {
            r#trait: r#trait.to_string(),
            args: inst.types.to_vec(),
            m: m.clone(),
            indices: vec![],
        },
        types: vec![],
        indices: vec![],
        evidence,
    };
    let Some((g, types, evs, impl_sig)) = fx.target(&target)? else {
        return Err(unsupported(
            "a runtime member implemented by a logical function",
        ));
    };
    let mut params = vec![];
    let mut args = vec![];
    for ((x, (mode, t)), (_, (_, ct))) in sig.params.iter().zip(&closed.params) {
        if !mentions_param(t) {
            fx.param(x, *mode, t, &mut params)?;
            fx.param_arg(x, *mode, &mut args)?;
            continue;
        }
        let l = fx.new_local(x, byte_ptr());
        params.push(Param {
            local: l,
            mode: Mode::Value,
            limits: None,
        });
        let rt = fx.rty(ct)?;
        if !rt.is_runtime() {
            continue;
        }
        let lend = |p: Place| match mode {
            CMode::Val => Arg::Value(Operand::Read(p)),
            CMode::Shr => Arg::Shared(p),
            CMode::Mut => Arg::Mutable(p),
        };
        let p = Place::local(fx.typed_pointer(l, rt)).deref();
        match (mode, ct) {
            // a lent tuple is lent one component at a time (`Fx::param`)
            (CMode::Shr | CMode::Mut, Ty::Tuple { elems, .. }) => {
                if !elems.is_empty() {
                    fx.lend_places(*mode, PlaceL::Whole(p, ct.clone()), &mut args)?
                }
            }
            _ => args.push(lend(p)),
        }
    }
    let FnResult::Owned { ty: ret } = &sig.ret else {
        return Err(unsupported(
            "a trait member that returns places, through a bound",
        ));
    };
    let value = match impl_sig.intrinsic {
        Some(i) => {
            let ins: Vec<Ty> = impl_sig.params.iter().map(|q| q.1.1.clone()).collect();
            fx.intrinsic(i, &ins, &impl_sig.ret, args)?
        }
        None => Value::Call(fx.callee(&g, types, evs)?, args),
    };
    let ret_rt = result_rty(cx, &closed.ret)?;
    let result = if mentions_param(ret) {
        let out = fx.new_local("out", byte_ptr());
        params.push(Param {
            local: out,
            mode: Mode::Value,
            limits: None,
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
) -> Result<(Fx<'a, 'p>, c::FnSig)> {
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
    Ok(std::iter::once("Self".to_string())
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
    evidence: Vec<c::Ev>,
) -> Result<Lowered> {
    let s = trait_subst(cx, r#trait, &inst.types)?;
    let (mut fx, _) = thunk_fx(cx, inst, r#trait, sig, &s)?;
    let own: Vec<Ty> = sig
        .type_params
        .iter()
        .map(|p| Ty::Param {
            name: p.name.clone(),
        })
        .collect();
    // the member's own type parameters meet their bounds by those bounds
    let own_ev = sig.type_params.iter().flat_map(c::kernel::bound_evs);
    // The table uses the member ABI. An override can spell a projected
    // argument or result concretely, so adapt its actual representation.
    let target = c::Target {
        callee: Callee::Member {
            r#trait: r#trait.to_string(),
            args: inst.types.to_vec(),
            m: m.to_string(),
            indices: vec![],
        },
        types: own,
        indices: vec![],
        evidence: evidence.into_iter().chain(own_ev).collect(),
    };
    let Some((g, types, evidence, closed)) = fx.target(&target)? else {
        return Err(unsupported(
            "a runtime member implemented by a logical function",
        ));
    };
    let call = c::Target {
        callee: Callee::Fn { g },
        types,
        indices: vec![],
        evidence,
    };
    let mut params = vec![];
    let mut records = FxMap::default();
    let mut tables = vec![];
    for p in &sig.type_params {
        let r = fx.new_local(&format!("{}.record", p.name), byte_ptr());
        params.push(Param {
            local: r,
            mode: Mode::Value,
            limits: None,
        });
        records.insert(p.name.clone(), r);
    }
    for p in &sig.type_params {
        for b in bound_refs(cx, p) {
            let l = fx.new_local(
                &format!("{}.{}", p.name, b.r#trait),
                RTy::ptr(RTy::table(&b.r#trait)),
            );
            params.push(Param {
                local: l,
                mode: Mode::Value,
                limits: None,
            });
            tables.push(TableSlot {
                param: p.name.clone(),
                bound: bound_at(cx, &b, &fx.params, &s, &fx.evs, &[]),
                local: l,
            });
        }
    }
    let mut binds = vec![];
    for ((x, (mode, decl)), (_, (_, ct))) in sig.params.iter().zip(&closed.params) {
        if !mentions_param(decl) {
            fx.param(x, *mode, ct, &mut params)?;
            continue;
        }
        let l = fx.new_local(x, byte_ptr());
        params.push(Param {
            local: l,
            mode: Mode::Value,
            limits: None,
        });
        if mentions_param(ct) {
            binds.push((x.clone(), Bind::Dyn(l, ct.clone())));
            continue;
        }
        let rt = fx.rty(ct)?;
        if !rt.is_runtime() {
            binds.push((x.clone(), Bind::Erased(ct.clone())));
            continue;
        }
        let p = Place::local(fx.typed_pointer(l, rt)).deref();
        binds.push((x.clone(), Bind::Place(p, ct.clone())));
    }
    let (FnResult::Owned { ty: decl_ret }, FnResult::Owned { ty: ret }) = (&sig.ret, &closed.ret)
    else {
        return Err(unsupported(
            "a trait member that returns places, through a bound",
        ));
    };
    let out = if mentions_param(decl_ret) {
        let l = fx.new_local("out", byte_ptr());
        params.push(Param {
            local: l,
            mode: Mode::Value,
            limits: None,
        });
        Some(l)
    } else {
        None
    };
    let result = if out.is_some() {
        RTy::unit()
    } else {
        result_rty(cx, &closed.ret)?
    };
    let mark = fx.new_local("mark", cx.usize_rty());
    fx.shared = Some(Shared {
        params: FxMap::default(),
        records: records.clone(),
        built: vec![],
        tables,
        out: None,
        mark,
        prologue: vec![],
        prologue_ids: HashSet::new(),
        layouts: vec![],
        pointers: vec![],
        result,
    });
    fx.entry(Stmt::Assign(Place::local(mark), Value::SlotMark));
    for p in &sig.type_params {
        fx.load_witness(&p.name, records[&p.name]);
    }
    for (x, b) in binds {
        fx.names.insert(x, b);
    }
    let args: Vec<CArg> = sig
        .params
        .iter()
        .map(|(x, (mode, _))| {
            let p = c::Place::Loc { x: x.clone() };
            match mode {
                CMode::Val => CArg::Val {
                    o: c::Operand::Move { p },
                },
                CMode::Shr => CArg::Shr { p },
                CMode::Mut => CArg::Mut { p },
            }
        })
        .collect();
    let dest = out.map(|o| Operand::Read(Place::local(o)));
    let value = match (out, mentions_param(ret)) {
        (Some(o), false) => {
            // A concrete result, written through the address it came with.
            let v = fx
                .call_shared(&call, &args, None)?
                .ok_or_else(|| unsupported("a call of a function that is not generic"))?;
            let dst = fx.typed_pointer(o, fx.rty(ret)?);
            fx.emit(Stmt::Assign(Place::local(dst).deref(), v));
            None
        }
        (Some(_), true) => {
            let v = fx
                .call_shared(&call, &args, dest)?
                .ok_or_else(|| unsupported("a call of a function that is not generic"))?;
            let u = fx.temp(RTy::unit());
            fx.emit(Stmt::Assign(Place::local(u), v));
            None
        }
        (None, _) => {
            let v = fx
                .call_shared(&call, &args, None)?
                .ok_or_else(|| unsupported("a call of a function that is not generic"))?;
            let r = fx.temp(result);
            fx.emit(Stmt::Assign(Place::local(r), v));
            Some(r)
        }
    };
    fx.emit(Stmt::SlotRelease(Operand::Read(Place::local(mark))));
    fx.emit(Stmt::Return(match value {
        Some(r) => Operand::Read(Place::local(r)),
        None => Operand::Unit,
    }));
    let mut all = fx.sh().prologue.clone();
    fx.flush(0, &mut all);
    let body = fx.emit(Stmt::Block(all));
    let result = fx.type_id(result);
    let name = format!("{}<thunk>", instance_name(inst));
    Ok(fx.finish(name, crate::Linkage::Internal, params, result, Some(body)))
}

fn ret_closed(sig: &c::FnSig) -> &Ty {
    match &sig.ret {
        FnResult::Owned { ty } => ty,
        FnResult::Places { .. } => unreachable!("an owned result"),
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
                true => name.clone(),
                false => format!("{name}<{}>", shown.join(", ")),
            };
            Ok((
                format!("{}<{of}>", super::super::SHARED_GLUE),
                Ty::Named {
                    name: name.clone(),
                    args: open,
                    indices: vec![],
                    evidence: Default::default(),
                },
                InstanceKey::SharedNamedGlue(name.as_str().into(), consts),
            ))
        }
        Ty::Tuple { elems, .. } => {
            let open = Ty::Tuple {
                elems: (0..elems.len())
                    .map(|i| Ty::Param {
                        name: format!("T{i}"),
                    })
                    .collect(),
                proofs: vec![],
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
    let names: Vec<String> = match t {
        Ty::Named { args, .. } | Ty::Tuple { elems: args, .. } => args
            .iter()
            .filter(|a| !is_const(a))
            .map(|a| match a {
                Ty::Param { name } => name.clone(),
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
        })
        .collect();
    let mark = fx.new_local("mark", cx.usize_rty());
    fx.shared = Some(Shared {
        params: FxMap::default(),
        records: FxMap::default(),
        built: vec![],
        tables: vec![],
        out: None,
        mark,
        prologue: vec![],
        prologue_ids: HashSet::new(),
        layouts: vec![],
        pointers: vec![],
        result: RTy::unit(),
    });
    fx.entry(Stmt::Assign(Place::local(mark), Value::SlotMark));
    let n = names.len();
    let bounds: Vec<(String, c::Bound)> = decl_params(cx, t)
        .iter()
        .flat_map(|p| bound_refs(cx, p).into_iter().map(|b| (p.name.clone(), b)))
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
                    .field(4)
                    .element(Index::Literal(i as u64)),
            )),
        ));
        fx.sh().records.insert(p.clone(), r);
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
                .field(4)
                .element(Index::Literal((n + j) as u64)),
            byte_ptr(),
        );
        fx.entry(Stmt::Assign(Place::local(l), Value::PointerCast(at, tid)));
        fx.sh().tables.push(TableSlot {
            param: p.clone(),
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

/// Whether a call at `types`, with the evidence `evs` for the bounds of
/// `params`, needs a concrete record or a table for a composite type.
/// A shared body has static tables for concrete types and the caller's tables
/// for parameters, but cannot make one. None if the types do not fit.
fn needs_concrete_record(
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
        !matches!(u, Ty::Param { .. })
            && bound_refs(cx, p).iter().any(|b| {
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
                    member_fn(cx, r#trait, &args, m, types, target.evidence.clone()).ok()?;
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
                out.push(c::Target {
                    callee: Callee::Fn { g: f.into() },
                    types: args.clone(),
                    indices: vec![],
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
    // A generic view can receive a descriptor or a sized place.
    // A single size/alignment pair cannot encode both conventions.
    if sig.type_params.iter().any(|p| p.byte_extent) {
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
    // Closed witnesses must have static tables in all profiles, and a
    // shared body is not given a const parameter's number. Until partial
    // specialization is available, specialize the entire instance.
    if (sig.type_params.iter()).any(|p| p.r#const || sig.closed.contains(&p.name)) {
        return Some(Requirement::concrete());
    }
    use proverb_core::generics::instances::{InstanceUse, instance_uses};
    // The built-in tuple scope's body is in no table.
    let built = match cx.fn_id(name) {
        Some(_) => None,
        None => cx.tuple_scope_fn(name).map(|(_, body)| body),
    };
    let mut targets = vec![];
    let mut concrete = false;
    let mut uses = vec![];
    match (cx.body_slot(name), &built) {
        (Some(slot), _) => cx.p.bodies.imports(slot, |request| uses.push(request)),
        (None, Some(body)) => instance_uses(body, |request, _| uses.push(request)),
        // An external declaration has no body to share.
        (None, None) => return Some(Requirement::concrete()),
    }
    for request in uses {
        match request {
            InstanceUse::Call(target) => targets.push(target),
            // A function pointer carries no type records. Its address must
            // name the adapter for the actual type arguments at this site.
            InstanceUse::Address(_, types) => concrete |= types.iter().any(mentions_param),
            InstanceUse::Lends(target, parts) => {
                concrete |= lends_dynamic_parts(cx, target, &parts);
            }
            InstanceUse::TraitValue(..) => {}
        }
    }
    // No program is built with a value of a type that asks for no alignment.
    // A shared body need not lay out what it points to.
    let mut written = vec![];
    match (cx.body_slot(name), &built) {
        (Some(slot), _) => cx.p.bodies.written_types(slot, |t| written.push(t)),
        (None, Some(body)) => body.written_types(&mut |t| written.push(t)),
        (None, None) => {}
    }
    let types = || sig.signature_types().chain(written.iter().copied());
    if concrete || types().any(|t| cx.is_misaligned(t)) {
        return Some(Requirement::concrete());
    }
    let mut ended = vec![];
    types().for_each(|t| drop_targets(cx, t, &mut ended));
    targets.extend(&ended);
    let mut needs = Requirement::default();
    let close = |types: &[Ty]| -> Vec<Ty> { types.iter().map(|t| cx.close(t, &vec![])).collect() };
    for target in targets {
        let types = close(&target.types);
        let (g, types, evidence) = match &target.callee {
            Callee::Fn { g } => (g.clone(), types, target.evidence.clone()),
            Callee::Member {
                r#trait, args, m, ..
            } => {
                let args = close(args);
                match args.first() {
                    // through the receiver's table: the member's own type
                    // parameters
                    Some(Ty::Param { .. }) => {
                        let record = || {
                            let members = runtime_members(cx, r#trait).ok()?;
                            let (_, sig) = members.into_iter().find(|(n, _)| n == m)?;
                            let outer = trait_subst(cx, r#trait, &args).ok()?;
                            let own = target.own_evidence(&sig.type_params);
                            needs_concrete_record(cx, &sig.type_params, &types, outer, own)
                        };
                        needs.concrete |= record() == Some(true);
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
            let record = cx.signature(&g).and_then(|sig| {
                needs_concrete_record(cx, &sig.type_params, &types, vec![], &evidence)
            });
            needs.concrete |= record == Some(true);
            needs.callees.push(g);
        }
    }
    (needs.concrete || !needs.callees.is_empty()).then_some(needs)
}
