//! One function instance, lowered: the work item of erasure.
//!
//! The lowered function refers to types and callees through tables of its
//! own ([`LocalSlots::types`], [`LocalSlots::callees`]); `link` maps them to the
//! program's. A `TypeId` in the function, and the struct or enum index of a
//! `Value::Struct` or `Value::Enum`, is an index into `types`; the function
//! index of a `Value::Call` or `Operand::Function` is an index into
//! `callees`.

use proverb_core::chapter13::lookup::declared;
use proverb_core::chapter13::{
    self as c, Arg as CArg, Callee, Const, FnResult, List, Mode as CMode, Ty,
};
use proverb_core::intern::{FxMap, Name};

mod asm;
mod enum_layout;
pub(crate) mod result;
pub(crate) mod rust;
mod shared;

use super::limits::limits;
use super::ty::{EvSubst, RTy, RTyKind, Subst, bind};
use super::{Cx, Instance, InstanceKey, Key, trait_decl, unsupported};
use crate::ir::*;
use crate::{IntegerValue, Result};
use shared::shared_sig;
pub(crate) use shared::{Constraints, RECORD, byte_ptr, integer, thunk_abi, u64_const};

// Recognize a checked body by its entire runtime shape, never its name.
// Keep the erased arguments and gives out of this test. They have already
// been checked in the defining library (CoreSpec.MoveForwarder.inner).
fn forwarded_move<'p>(sig: &c::FnSig, body: &'p c::Stmt) -> Option<&'p str> {
    // A logical binding is erased even when it records a snapshot of
    // the moved argument. Never skip a runtime assignment or loan.
    fn strip(mut stmt: &c::Stmt) -> &c::Stmt {
        while let c::Stmt::LetE { rest, .. } = stmt {
            stmt = rest;
        }
        stmt
    }
    if sig.c_abi || sig.drop_def || sig.erased || sig.intrinsic.is_some() {
        return None;
    }
    let [a, b] = sig.type_params.as_slice() else {
        return None;
    };
    let [(param, (CMode::Val, Ty::Param { name: src }))] = sig.params.as_slice() else {
        return None;
    };
    let FnResult::Owned {
        ty: Ty::Param { name: dst },
    } = &sig.ret
    else {
        return None;
    };
    let c::Stmt::Var {
        x: tmp,
        ty: Ty::Param { name: t },
        rest,
    } = strip(body)
    else {
        return None;
    };
    let c::Stmt::Assign {
        p: c::Place::Loc { x: lhs },
        r: c::RVal::Call { f, args, apart, .. },
        rest,
    } = strip(rest)
    else {
        return None;
    };
    let c::Stmt::Ret {
        o: c::Operand::Move {
            p: c::Place::Loc { x: rhs },
        },
        ..
    } = strip(rest)
    else {
        return None;
    };
    let [
        CArg::Val {
            o: c::Operand::Move {
                p: c::Place::Loc { x },
            },
        },
    ] = args.as_slice()
    else {
        return None;
    };
    let Callee::Fn { g } = &f.callee else {
        return None;
    };
    let [Ty::Param { name: u }, Ty::Param { name: v }] = f.types.as_slice() else {
        return None;
    };
    (src == &a.name
        && dst == &b.name
        && t == dst
        && tmp == lhs
        && tmp == rhs
        && tmp != param
        && x == param
        && u == src
        && v == dst
        // The result selector of move_image is a logical argument.
        // Both it and the original selector-free move have one operand.
        && f.indices.len() <= 1
        && f.evidence.is_empty()
        && apart.is_empty())
    .then_some(g)
}

/// A local data relocation. A table slot indexes only this body's table
/// requests. No program-wide static ID appears in a lowered function.
#[derive(Clone, PartialEq, Eq)]
pub(crate) enum Data {
    Static(String),
    Table(usize),
}

pub(crate) struct Lowered {
    pub(super) reads: Vec<Option<usize>>,
    pub(crate) function: Function,
    pub(crate) slots: LocalSlots,
}

impl Lowered {
    pub(super) fn into_parts(self) -> (Function, LocalSlots) {
        (self.function, self.slots)
    }
}

/// A table at a concrete type, with the type's evidence for the table's
/// trait (`core.check.evidence`).
pub(crate) type TableAt = (super::Table, Ty, c::List<c::Ev>);

/// Ordered local indices for one instance. Relocation reads these tables
/// without changing them. Only the function needs a writable copy.
#[derive(PartialEq, Eq)]
pub(crate) struct LocalSlots {
    /// Computed once by the lowering worker and retained across live relinks.
    pub(crate) generated_symbol: Option<[u8; 32]>,
    /// The name of the generic import that it is an instance of
    /// ([`crate::Program::imported_instances`]).
    pub(crate) imported: Option<String>,
    /// What the function is in Rust ([`crate::Program::rust_calls`]).
    pub(crate) rust: Option<crate::RustCall>,
    pub(crate) data: Vec<Data>,
    pub(crate) types: Vec<RTy>,
    pub(crate) callees: Vec<Instance>,
    /// The member tables it refers to.
    pub(crate) tables: Vec<TableAt>,
    /// What tells the concrete type of each of `tables` apart, computed by
    /// the lowering worker too.
    pub(crate) receivers: Vec<super::ClosedType>,
    /// The members it calls through a table given at run time, each once:
    /// the trait and the entry's position.
    pub(crate) members: Vec<(Name, usize)>,
    /// The members with a default that it calls at a receiver given at run
    /// time, each once: the trait and the member. An implementation decides
    /// whether such a call needs a table.
    pub(crate) defaults: Vec<(Name, Name)>,
}

/// What a name stands for.
#[derive(Debug, Clone)]
enum Bind {
    /// A place of this type.
    Place(Place, Ty),
    /// A borrowed tuple: one place per component, none for a logical one.
    Split(Vec<Option<Place>>, Ty),
    /// A nested borrowed tuple. Its leaves remain separate addresses.
    Group(Vec<Bind>, Ty),
    /// Something of a logical type.
    Erased(Ty),
    /// In a shared body, a place of a type that mentions a type parameter:
    /// the local holding its address (`shared`).
    Dyn(LocalId, Ty),
}

/// The leaves of a nested borrowed tuple, each beside the part of `whole`, a
/// value of the same type in one place, that belongs to it.
fn group_leaves(parts: &[Bind], whole: &Place) -> Vec<(Place, Place)> {
    let mut leaves = vec![];
    let runtime = parts.iter().filter(|b| !matches!(b, Bind::Erased(_)));
    for (i, b) in runtime.enumerate() {
        let from = whole.clone().then(Proj::Field(i));
        match b {
            Bind::Group(bs, _) => leaves.extend(group_leaves(bs, &from)),
            Bind::Place(p, _) => leaves.push((p.clone(), from)),
            // `read_group` and `lend_places` refuse any other leaf
            _ => {}
        }
    }
    leaves
}

fn lend(mode: CMode, p: Place) -> Arg {
    match mode {
        CMode::Mut => Arg::Mutable(p),
        _ => Arg::Shared(p),
    }
}

impl Bind {
    fn ty(&self) -> &Ty {
        match self {
            Self::Place(_, t)
            | Self::Split(_, t)
            | Self::Group(_, t)
            | Self::Erased(t)
            | Self::Dyn(_, t) => t,
        }
    }

    fn as_place(&self) -> PlaceL {
        match self {
            Self::Place(path, t) => PlaceL::Whole(path.clone(), t.clone()),
            Self::Group(parts, t) => PlaceL::Group(parts.clone(), t.clone()),
            Self::Split(parts, t) => PlaceL::Split(parts.clone(), t.clone()),
            Self::Erased(t) => PlaceL::Erased(t.clone()),
            Self::Dyn(l, t) => PlaceL::Dyn(*l, t.clone()),
        }
    }
}

/// The value a `Slot` holds (`Kernel.slotOf`).
const FULL: Proj = Proj::Payload {
    variant: 1,
    field: 0,
};

/// The parts of tuples that a call wrote to a copy: each part's own place, and
/// where its new value is.
type Copied = Vec<(Place, Place)>;

/// A place of the core, lowered.
enum PlaceL {
    Whole(Place, Ty),
    Split(Vec<Option<Place>>, Ty),
    /// A nested borrowed tuple. Its leaves remain separate addresses.
    Group(Vec<Bind>, Ty),
    /// The payload of a variant: the enum's place, the variant, its payload.
    Payload(Place, usize, Vec<Ty>),
    Erased(Ty),
    /// In a shared body, a place of a type that mentions a type parameter:
    /// the local holding its address.
    Dyn(LocalId, Ty),
    /// The payload of a variant of a dynamic enum: the local holding the
    /// enum's address, its type, the variant.
    DynPayload(LocalId, Ty, usize),
}

struct Fx<'a, 'p> {
    cx: &'a Cx<'p>,
    reads: Vec<Option<usize>>,
    s: Subst,
    locals: Vec<Local>,
    stmts: Vec<Stmt>,
    // Statements owned by a branch or loop inside an expression.
    branch_arms: std::collections::HashSet<usize>,
    types: Vec<RTy>,
    type_ids: FxMap<RTy, usize>,
    callees: Vec<Instance>,
    callee_ids: FxMap<Key, usize>,
    names: FxMap<String, Bind>,
    labels: FxMap<String, (usize, usize)>,
    /// Slots allocated after opening a package. A jump releases just
    /// those made since its destination came into scope.
    opened_marks: Vec<LocalId>,
    next_label: usize,
    /// Set when lowering a shared body.
    shared: Option<shared::Shared>,
    /// The local that holds each pointer named for a place, where the
    /// program uses its address at run time (`core.rval.addr`).
    pointers: FxMap<String, LocalId>,
    /// The names a statement of the body ends with `end` (`EndE`): a `var`
    /// of one of these names gets a `Start` at its declaration, so that a
    /// backend knows where the local's lifetime begins. Set from the whole
    /// body before it is lowered, since an `end` may lie in a loop or a
    /// branch outside the declaration.
    ended: std::collections::HashSet<String>,
    /// Witnesses are local to an open, never hoisted to the prologue.
    opened: Vec<shared::Opened>,
    /// The type parameters a shared body keeps, whose bounds may fix their
    /// associated types; none in a body at closed types.
    scope: Vec<c::TyParam>,
    /// The type parameters `s` replaces, and the evidence for each one's
    /// bounds at its type (`core.check.evidence`).
    params: Vec<c::TyParam>,
    evs: EvSubst,
    data: Vec<Data>,
    tables: Vec<TableAt>,
    members: Vec<(Name, usize)>,
    defaults: Vec<(Name, Name)>,
}

fn tuple_index(f: &str) -> Result<usize> {
    c::component_of(f).ok_or_else(|| unsupported("a tuple component that is not a number"))
}

/// The position of `i` among the runtime entries before it.
fn runtime_position(rts: &[RTy], i: usize) -> usize {
    rts[..i].iter().filter(|t| t.is_runtime()).count()
}

impl<'p> Fx<'_, 'p> {
    fn emit(&mut self, s: Stmt) -> StmtId {
        self.stmts.push(s);
        StmtId(self.stmts.len() - 1)
    }

    fn type_id(&mut self, t: RTy) -> TypeId {
        if let Some(id) = self.type_ids.get(&t) {
            return TypeId(*id);
        }
        self.types.push(t);
        self.type_ids.insert(t, self.types.len() - 1);
        TypeId(self.types.len() - 1)
    }

    fn rty(&self, t: &Ty) -> Result<RTy> {
        self.cx.rty(t)
    }

    fn close(&self, t: &Ty) -> Ty {
        self.cx
            .close_ev(t, &self.s, &self.evs, &self.params, &self.scope)
    }

    /// Evidence with the function's type parameters replaced, a bound of
    /// one becoming the evidence for it (Erase.lean `closeEv`).
    fn close_evidence(&self, e: &c::Ev) -> c::Ev {
        self.cx
            .subst_ev(&self.s, &self.evs, &self.params, e)
            .unwrap_or_else(|| e.clone())
    }

    fn new_local(&mut self, name: &str, t: RTy) -> LocalId {
        let ty = self.type_id(t);
        self.locals.push(Local {
            name: name.to_string(),
            ty,
        });
        LocalId(self.locals.len() - 1)
    }

    fn temp(&mut self, t: RTy) -> LocalId {
        let n = self.locals.len();
        self.new_local(&format!("$t{n}"), t)
    }

    /// The instance of a function at type arguments. A primitive operation
    /// has none: its calls are machine operations (`Self::intrinsic`).
    fn callee(
        &mut self,
        name: &str,
        types: c::List<Ty>,
        evidence: c::List<c::Ev>,
    ) -> Result<usize> {
        if self.read_sig(name).is_some_and(|s| s.intrinsic.is_some()) {
            return Err(unsupported(
                "a primitive operation used as a function value",
            ));
        }
        let (arguments, chosen) = self.cx.instance_at(&types, &evidence)?;
        let key = InstanceKey::Function {
            name: name.into(),
            arguments,
            chosen,
        };
        Ok(self.callee_id(name, types, evidence, key))
    }

    /// The number of a callee, which the first call of it gives.
    fn callee_id(
        &mut self,
        name: &str,
        types: impl Into<c::List<Ty>>,
        evidence: impl Into<c::List<c::Ev>>,
        key: impl Into<Key>,
    ) -> usize {
        let (key, callees) = (key.into(), &mut self.callees);
        *self.callee_ids.entry(key).or_insert_with(|| {
            callees.push(Instance::new(name, types, evidence, key));
            callees.len() - 1
        })
    }

    /// The function that foreign code calls for the `extern fn` or the
    /// imported function `name` of the signature `sig`.
    fn foreign_callee(
        &mut self,
        name: &str,
        sig: &c::FnSig,
        types: c::List<Ty>,
        evidence: c::List<c::Ev>,
    ) -> Result<usize> {
        if self.cx.body(name).is_none() || !result::converts(self.cx, sig)? {
            return self.callee(name, types, evidence);
        }
        let (arguments, chosen) = self.cx.instance_at(&types, &evidence)?;
        let key = result::key(name, arguments, chosen);
        Ok(self.callee_id(name, types, evidence, key))
    }

    // ---- places and operands ----

    fn data_place(&mut self, data: Data) -> Place {
        let id = self
            .data
            .iter()
            .position(|d| *d == data)
            .unwrap_or_else(|| {
                self.data.push(data);
                self.data.len() - 1
            });
        Place::static_(id)
    }

    fn place(&mut self, p: &c::Place) -> Result<PlaceL> {
        Ok(match p {
            c::Place::AnyPayload { p } => {
                let PlaceL::Whole(path, Ty::Any { body, .. }) = self.place(p)? else {
                    return Err(unsupported("a trait value"));
                };
                // a Phantom payload has no field (`erase.phantom`)
                if self.rty(&body).is_ok_and(|r| !r.is_runtime()) {
                    PlaceL::Erased(*body)
                } else {
                    PlaceL::Whole(path.field(0), *body)
                }
            }
            c::Place::Loc { x } => self
                .names
                .get(x)
                .ok_or_else(|| unsupported("a name bound by no statement"))?
                .as_place(),
            c::Place::ElemAt { .. } => return Err(unsupported("an index that is a term")),
            c::Place::Stat { x } => {
                let i = *self
                    .cx
                    .static_ids
                    .get(x.as_str())
                    .ok_or_else(|| unsupported("a static with no runtime value"))?;
                let decl = self.cx.statics[i].decl;
                let data = self.data_place(Data::Static(x.clone()));
                match decl.init.text() {
                    // A `str` place is its bytes as a slice; the static
                    // stores them as an array.
                    Some(value) => {
                        let tmp = self.temp(RTy::str());
                        self.emit(Stmt::Assign(
                            Place::local(tmp),
                            Value::Range(
                                data,
                                Index::Literal(0),
                                Index::Literal(value.len() as u64),
                            ),
                        ));
                        PlaceL::Whole(Place::local(tmp), Ty::Str)
                    }
                    None => PlaceL::Whole(data, decl.ty.clone()),
                }
            }
            c::Place::Field { p, f } => match self.place(p)? {
                PlaceL::Whole(path, t) => self.field(path, &t, f)?,
                PlaceL::Dyn(l, t) => self.dyn_field(l, &t, f)?,
                PlaceL::Group(parts, _) => parts
                    .get(tuple_index(f)?)
                    .ok_or_else(|| unsupported("a tuple component out of range"))?
                    .as_place(),
                PlaceL::Split(parts, t) => {
                    let i = tuple_index(f)?;
                    let Ty::Tuple { elems, .. } = &t else {
                        return Err(unsupported("a split place that is not a tuple"));
                    };
                    let ti = elems
                        .get(i)
                        .cloned()
                        .ok_or_else(|| unsupported("a tuple component out of range"))?;
                    match parts.get(i).cloned().flatten() {
                        Some(path) => PlaceL::Whole(path, ti),
                        None => PlaceL::Erased(ti),
                    }
                }
                PlaceL::Payload(path, v, tys) => {
                    let i = tuple_index(f)?;
                    let ti = tys
                        .get(i)
                        .cloned()
                        .ok_or_else(|| unsupported("a payload field out of range"))?;
                    let rts = tys
                        .iter()
                        .map(|t| self.rty(t))
                        .collect::<Result<Vec<_>>>()?;
                    if rts[i].is_runtime() {
                        PlaceL::Whole(
                            path.then(Proj::Payload {
                                variant: v,
                                field: runtime_position(&rts, i),
                            }),
                            ti,
                        )
                    } else {
                        PlaceL::Erased(ti)
                    }
                }
                PlaceL::DynPayload(l, t, v) => {
                    let j = tuple_index(f)?;
                    self.dyn_payload_field(l, &t, v, j)?
                }
                PlaceL::Erased(_) => PlaceL::Erased(Ty::logical(c::LogicalTy::None)),
            },
            c::Place::Elem { p, index, .. } => {
                let base = self.place(p)?;
                if let PlaceL::Dyn(l, Ty::Array { elem, .. }) = &base {
                    // An element of an array of a generic type: its index
                    // times the element's size past the array's address.
                    let (l, elem) = (*l, (**elem).clone());
                    let ix = match self.index(index)? {
                        Index::Local(x) => Operand::Read(Place::local(x)),
                        Index::Deref(x) => Operand::Read(Place::local(x).deref()),
                        Index::Literal(n) => self.cx.usize_const(n),
                    };
                    let (size, _) = self.witness(&elem)?;
                    let off = self.temp(self.cx.usize_rty());
                    self.emit(Stmt::Assign(
                        Place::local(off),
                        Value::Prim(Op::Mul, Overflow::Proved, ix, size),
                    ));
                    return self.dyn_part(l, Operand::Read(Place::local(off)), elem);
                }
                let PlaceL::Whole(path, t) = base else {
                    return Err(unsupported("an element of a place that is not whole"));
                };
                let elem = match &t {
                    Ty::Array { elem, .. } | Ty::Slice { elem } => (**elem).clone(),
                    Ty::Str => Ty::Int {
                        width: 8,
                        signed: false,
                        size: false,
                    },
                    _ => return Err(unsupported("an element of a value that is not an array")),
                };
                let ix = self.index(index)?;
                PlaceL::Whole(path.then(Proj::Element(ix)), elem)
            }
            c::Place::Fixed { p, width, .. } => {
                let PlaceL::Whole(path, Ty::Slice { elem }) = self.place(p)? else {
                    return Err(unsupported("an array loan without a slice"));
                };
                let t = self.close(&Ty::Array {
                    elem: elem.clone(),
                    len: width.clone(),
                });
                if shared::mentions_param(&t) {
                    PlaceL::Dyn(self.slice_storage(path, *elem)?.0, t)
                } else {
                    let rt = self.rty(&t)?;
                    if rt.is_runtime() {
                        let (addr, _) = self.slice_storage(path, *elem)?;
                        let ptr = self.typed_pointer(addr, rt);
                        PlaceL::Whole(Place::local(ptr).deref(), t)
                    } else {
                        PlaceL::Erased(t)
                    }
                }
            }
            c::Place::Range { p, lo, hi, .. } => {
                let PlaceL::Whole(path, t) = self.place(p)? else {
                    return Err(unsupported("a range of a place that is not whole"));
                };
                let (slice, rt) = match &t {
                    Ty::Array { elem, .. } | Ty::Slice { elem } => (
                        Ty::Slice { elem: elem.clone() },
                        RTy::slice(self.rty(elem)?),
                    ),
                    Ty::Str => (Ty::Str, RTy::str()),
                    _ => return Err(unsupported("a range of a value that is not an array")),
                };
                let lo = self.index(lo)?;
                let hi = self.index(hi)?;
                let base = path.clone();
                let tmp = self.temp(rt);
                self.emit(Stmt::Assign(Place::local(tmp), Value::Range(base, lo, hi)));
                PlaceL::Whole(Place::local(tmp), slice)
            }
            c::Place::Payload { p, variant } => {
                let (path, t) = match self.place(p)? {
                    PlaceL::Whole(path, t) => (path, t),
                    PlaceL::Dyn(l, t) => {
                        let v = self
                            .cx
                            .enum_variants(&t)?
                            .iter()
                            .position(|(n, _)| n == variant)
                            .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
                        return Ok(PlaceL::DynPayload(l, t, v));
                    }
                    _ => return Err(unsupported("a payload of a place that is not whole")),
                };
                let variants = self.cx.enum_variants(&t)?;
                let v = variants
                    .iter()
                    .position(|(n, _)| n == variant)
                    .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
                PlaceL::Payload(path, v, variants[v].1.clone())
            }
        })
    }

    fn field(&mut self, path: Place, t: &Ty, f: &str) -> Result<PlaceL> {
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
        let rts = tys
            .iter()
            .map(|t| self.rty(t))
            .collect::<Result<Vec<_>>>()?;
        let ti = tys
            .get(i)
            .cloned()
            .ok_or_else(|| unsupported("a tuple component out of range"))?;
        Ok(if rts[i].is_runtime() {
            PlaceL::Whole(path.then(Proj::Field(runtime_position(&rts, i))), ti)
        } else {
            PlaceL::Erased(ti)
        })
    }

    fn index(&mut self, o: &c::Operand) -> Result<Index> {
        match o {
            c::Operand::Const {
                c: Const::Int { value, .. },
            } => Ok(Index::Literal(
                value
                    .to_u128()
                    .and_then(|v| u64::try_from(v).ok())
                    .ok_or_else(|| unsupported("an index out of range"))?,
            )),
            c::Operand::Copy { p } | c::Operand::Move { p } => {
                let PlaceL::Whole(path, t) = self.place(p)? else {
                    return Err(unsupported("an index that is not a whole place"));
                };
                match (path.root, path.path.as_slice()) {
                    (Root::Local(l), []) => Ok(Index::Local(l)),
                    (Root::Local(l), [Proj::Deref]) => Ok(Index::Deref(l)),
                    _ => {
                        let rt = self.rty(&t)?;
                        let tmp = self.temp(rt);
                        let from = path.clone();
                        self.emit(Stmt::Assign(
                            Place::local(tmp),
                            Value::Use(Operand::Read(from)),
                        ));
                        Ok(Index::Local(tmp))
                    }
                }
            }
            c::Operand::OffsetOf { .. } => {
                let value = self
                    .operand(o)?
                    .ok_or_else(|| unsupported("an offset without a value"))?;
                let tmp = self.temp(self.cx.usize_rty());
                self.emit(Stmt::Assign(Place::local(tmp), Value::Use(value)));
                Ok(Index::Local(tmp))
            }
            c::Operand::Param { n } => Ok(Index::Literal(self.const_value(n)?)),
            _ => Err(unsupported("an index that is not an integer")),
        }
    }

    /// The number the const parameter `n` is in this instance.
    fn const_value(&self, n: &str) -> Result<u64> {
        let n = c::Len::Param { name: n.into() };
        super::ty::number(&n.subst(&self.s))
    }

    /// An index fixed where it is evaluated: a literal or a fresh temporary.
    fn fixed(&mut self, ix: Index, t: RTy) -> Index {
        match ix {
            Index::Literal(_) => ix,
            Index::Local(l) | Index::Deref(l) => {
                let from = if matches!(ix, Index::Deref(_)) {
                    Place::local(l).deref()
                } else {
                    Place::local(l)
                };
                let tmp = self.temp(t);
                self.emit(Stmt::Assign(
                    Place::local(tmp),
                    Value::Use(Operand::Read(from)),
                ));
                Index::Local(tmp)
            }
        }
    }

    /// The operand, or nothing for a value of a logical type.
    fn operand(&mut self, o: &c::Operand) -> Result<Option<Operand>> {
        Ok(self.operand_moved(o)?.0)
    }

    /// [`Self::operand`] with whether it was a `move` of a whole place,
    /// which only a `Whole` place of a runtime type can be.
    fn operand_moved(&mut self, o: &c::Operand) -> Result<(Option<Operand>, bool)> {
        Ok(match o {
            c::Operand::Copy { p } => self.operand_place(p, false)?,
            c::Operand::Move { p } => self.operand_place(p, true)?,
            _ => (self.operand_rest(o)?, false),
        })
    }

    /// The operand of a `copy` or a `move` of `p`, and whether it was a
    /// `move` of a whole place.
    fn operand_place(&mut self, p: &c::Place, moved: bool) -> Result<(Option<Operand>, bool)> {
        Ok(match self.place(p)? {
            PlaceL::Whole(path, t) => {
                if self.rty(&t)?.is_runtime() {
                    (Some(Operand::Read(path.clone())), moved)
                } else {
                    (None, false)
                }
            }
            PlaceL::Group(parts, t) => (self.read_group(&parts, &t)?, false),
            PlaceL::Split(parts, _) if parts.is_empty() => (Some(Operand::Unit), false),
            PlaceL::Split(parts, t) => {
                let rt = self.rty(&t)?;
                let ops = parts
                    .iter()
                    .flatten()
                    .map(|p| Operand::Read(p.clone()))
                    .collect();
                let tmp = self.temp(rt);
                let sid = self.type_id(rt).0;
                self.emit(Stmt::Assign(Place::local(tmp), Value::Struct(sid, ops)));
                (Some(Operand::Read(Place::local(tmp))), false)
            }
            PlaceL::Payload(..) | PlaceL::DynPayload(..) => {
                return Err(unsupported("a whole payload as a value"));
            }
            PlaceL::Erased(_) => (None, false),
            PlaceL::Dyn(..) => {
                return Err(unsupported(
                    "a value of a type parameter where a scalar is needed",
                ));
            }
        })
    }

    /// The operand of an operand that is not a `copy` or a `move`.
    fn operand_rest(&mut self, o: &c::Operand) -> Result<Option<Operand>> {
        Ok(match o {
            c::Operand::Copy { .. } | c::Operand::Move { .. } => {
                unreachable!("`operand_moved` handles copies and moves")
            }
            c::Operand::Const { c } => {
                // The program's type table holds every integer type an
                // operand has, even one no local has.
                if let Const::Int { width, signed, .. } = c {
                    self.type_id(RTy::int(*width, *signed));
                }
                Some(constant(c)?)
            }
            c::Operand::Param { n } => {
                self.type_id(self.cx.usize_rty());
                Some(self.cx.usize_const(self.const_value(n)?))
            }
            c::Operand::OffsetOf { record, field } => {
                let t = self.close(record);
                let fs = self.cx.struct_fields(&t)?;
                let i = fs
                    .iter()
                    .position(|(name, _)| name == field)
                    .ok_or_else(|| unsupported("no such record field"))?;
                self.type_id(self.cx.usize_rty());
                if self.is_dyn(&t) {
                    Some(self.dynamic_offset(&t, i)?)
                } else {
                    let rts = fs
                        .iter()
                        .map(|(_, f)| self.rty(f))
                        .collect::<Result<Vec<_>>>()?;
                    if !rts[i].is_runtime() {
                        return Err(unsupported("an erased field has no offset"));
                    }
                    let id = self.type_id(self.rty(&t)?);
                    Some(Operand::OffsetOf(id, runtime_position(&rts, i)))
                }
            }
            c::Operand::FnAddr {
                g, types, evidence, ..
            } => {
                let types: c::List<Ty> = types.iter().map(|t| self.close(t)).collect();
                let evidence: c::List<c::Ev> =
                    evidence.iter().map(|e| self.close_evidence(e)).collect();
                let sig = self.read_sig(g);
                Some(match sig.filter(|sig| sig.c_abi) {
                    Some(sig) => Operand::ForeignFn(self.foreign_callee(g, &sig, types, evidence)?),
                    None => Operand::Function(self.callee(g, types, evidence)?),
                })
            }
            c::Operand::StaticAddr { p } => {
                let PlaceL::Whole(path, t) = self.place(p)? else {
                    return Err(unsupported("the address of a place that is not whole"));
                };
                // the place of a slice or text is its address and length
                if self.cx.descriptor(&t)? {
                    return Ok(Some(Operand::Read(path)));
                }
                let tmp = self.temp(RTy::r#static(self.rty(&t)?));
                self.emit(Stmt::Assign(Place::local(tmp), Value::Address(path)));
                Some(Operand::Read(Place::local(tmp)))
            }
        })
    }

    fn operands(&mut self, os: &[c::Operand]) -> Result<Vec<Operand>> {
        let mut out = vec![];
        for o in os {
            out.extend(self.operand(o)?);
        }
        Ok(out)
    }

    // ---- calls ----

    /// The function a target names, its type arguments, the evidence for its
    /// bounds there, and its declaration, or nothing for an erased function.
    fn resolve(&mut self, f: &c::Target) -> Result<Option<Called<'p>>> {
        let (g, types, evs) = self.callee_at(f)?;
        let Some(sig) = self.read_sig(&g) else {
            return Ok(None);
        };
        Ok(Some(Called { g, types, evs, sig }))
    }

    /// The function a target names, its type arguments and its evidence.
    fn callee_at(&self, f: &c::Target) -> Result<Resolved3> {
        let types: c::List<Ty> = f.types.iter().map(|t| self.close(t)).collect();
        let evs: c::List<c::Ev> = f.evidence.iter().map(|e| self.close_evidence(e)).collect();
        Ok(match &f.callee {
            Callee::Fn { g } => (*g, types, evs),
            Callee::Member {
                r#trait, args, m, ..
            } => {
                let args: Vec<Ty> = args.iter().map(|t| self.close(t)).collect();
                member_fn(self.cx, r#trait, &args, m, types, evs)?
            }
        })
    }

    /// The signature of what a call runs, at its type arguments.
    fn signature_at(&self, f: &Called<'_>) -> Result<RuntimeSig> {
        let s = bind(&f.sig.type_params, &f.types)?;
        let es = c::kernel::evidence_for(&f.sig.type_params, &f.evs);
        Ok(close_sig_ev(self.cx, &f.sig, &s, &es, &self.scope))
    }

    /// [`Self::resolve`] with the signature at the type arguments.
    fn target(&mut self, f: &c::Target) -> Result<Option<Resolved>> {
        let Some(f) = self.resolve(f)? else {
            return Ok(None);
        };
        let sig = self.signature_at(&f)?;
        Ok(Some((f.g.to_string(), f.types, f.evs, sig)))
    }

    /// `hold x = f(..)` of an erased accessor (`fn.erase`): the call is
    /// removed, and `x` names places that have no run-time part. False
    /// where `f` is not erased.
    fn hold_erased(&mut self, x: &str, f: &c::Target) -> Result<bool> {
        // A bound's member has no implementation chosen in a shared body.
        if let Callee::Member { args, .. } = &f.callee
            && args.iter().any(|t| shared::mentions_param(&self.close(t)))
        {
            return Ok(false);
        }
        let (g, types, evs) = self.callee_at(f)?;
        let Some(sig) = self.cx.erased_signature(&g) else {
            return Ok(false);
        };
        let sig = std::borrow::Cow::Borrowed(sig);
        let sig = self.signature_at(&Called { g, types, evs, sig })?;
        let FnResult::Places { components } = &sig.ret else {
            return Err(unsupported("a hold of a call that yields no place"));
        };
        for (_, t) in components {
            if self.rty(t)?.is_runtime() {
                return Err(unsupported("an erased accessor of a runtime place"));
            }
        }
        let bind = match components.as_slice() {
            [(_, t)] => Bind::Erased(t.clone()),
            _ => Bind::Split(
                vec![None; components.len()],
                Ty::tuple(components.iter().map(|c| c.1.clone()).collect()),
            ),
        };
        self.names.insert(x.to_string(), bind);
        Ok(true)
    }

    fn args(&mut self, params: &[(String, (CMode, Ty))], args: &[CArg]) -> Result<Vec<Arg>> {
        if params.len() != args.len() {
            return Err(unsupported("a call with the wrong number of arguments"));
        }
        let mut out = vec![];
        for ((_, (mode, t)), a) in params.iter().zip(args) {
            self.arg(*mode, t, a, &mut out)?;
        }
        Ok(out)
    }

    /// The arguments of a call of `g`, whose signature is `sig` at the call,
    /// and what to write back after it.
    fn call_args(
        &mut self,
        declared: &c::FnSig,
        sig: &RuntimeSig,
        args: &[CArg],
    ) -> Result<(Vec<Arg>, Copied)> {
        let mut back = vec![];
        if !declared.c_abi {
            return Ok((self.args(&sig.params, args)?, back));
        }
        if sig.params.len() != args.len() {
            return Err(unsupported("a call with the wrong number of arguments"));
        }
        let mut out = vec![];
        for (((_, (mode, t)), (_, (_, d))), a) in sig.params.iter().zip(&declared.params).zip(args)
        {
            if one_address(*mode, d) {
                self.address_arg(*mode, t, a, &mut out, &mut back)?;
            } else {
                self.arg(*mode, t, a, &mut out)?;
            }
        }
        Ok((out, back))
    }

    /// The function that calls through a pointer of the closed `extern fn` type
    /// `t`.
    fn foreign_call(&mut self, t: &Ty) -> Result<usize> {
        let key = InstanceKey::ForeignCall(self.cx.closed_type(t, &[])?);
        Ok(self.callee_id(super::FOREIGN_CALL, vec![t.clone()], vec![], key))
    }

    /// The value of a call that gives a `t`, after which each place of `back`
    /// gets what the call left in the tuple that stood for it
    /// ([`Fx::joined`]).
    fn written_back(&mut self, call: Value, t: RTy, back: Copied) -> Value {
        if back.is_empty() {
            return call;
        }
        let value = Place::local(self.temp(t));
        self.emit(Stmt::Assign(value.clone(), call));
        for (to, p) in back {
            self.emit(Stmt::Assign(to, Value::Use(Operand::Read(p))));
        }
        Value::Use(Operand::Read(value))
    }

    /// Lend one place by the one address that a C function takes for it
    /// ([`one_address`]). A tuple whose parts lie apart is copied for the call.
    fn address_arg(
        &mut self,
        mode: CMode,
        t: &Ty,
        a: &CArg,
        out: &mut Vec<Arg>,
        back: &mut Copied,
    ) -> Result<()> {
        let lent = match a {
            CArg::Shr { p } | CArg::Mut { p } => match self.place(p)? {
                PlaceL::Whole(path, pt) if self.rty(&pt)?.is_runtime() => path,
                PlaceL::Whole(..) | PlaceL::Erased(_) => self.empty_place(),
                PlaceL::Split(parts, _) => {
                    self.joined(mode, t, parts.into_iter().flatten().collect(), back)?
                }
                PlaceL::Group(bs, _) => match self.read_group(&bs, t)? {
                    Some(Operand::Read(p)) => p,
                    _ => self.empty_place(),
                },
                _ => return Err(unsupported("lending a part of a value to C")),
            },
            CArg::Muts { ps, shape }
                if !shape.is_empty()
                    && *shape != *proverb_core::chapter13::mut_shape(ps.len(), &[]) =>
            {
                // a C function takes one address for the places in a row only
                return Err(unsupported("lending parts of a value to C"));
            }
            CArg::Group { ps, .. } | CArg::Shrs { ps } | CArg::Muts { ps, .. } => {
                let mut parts = vec![];
                for p in ps {
                    match self.place(p)? {
                        PlaceL::Whole(path, pt) => {
                            if self.rty(&pt)?.is_runtime() {
                                parts.push(path);
                            }
                        }
                        PlaceL::Erased(_) => {}
                        _ => return Err(unsupported("lending parts of a value to C")),
                    }
                }
                self.joined(mode, t, parts, back)?
            }
            CArg::Val { .. } => return Err(unsupported("a value where C takes an address")),
            CArg::Mem { .. } | CArg::MemAt { .. } | CArg::Part { .. } | CArg::Addr { .. } => {
                return Err(unsupported("an instruction's operand passed to C"));
            }
        };
        out.push(match mode {
            CMode::Mut => Arg::Mutable(lent),
            _ => Arg::Shared(lent),
        });
        Ok(())
    }

    /// A place of no bytes, for a value that does not exist at run time.
    fn empty_place(&mut self) -> Place {
        let place = Place::local(self.temp(RTy::unit()));
        self.emit(Stmt::Assign(place.clone(), Value::Use(Operand::Unit)));
        place
    }

    /// A tuple of the type `t` with the values of `parts`, which go back to
    /// their places after a call that may write them.
    fn joined(
        &mut self,
        mode: CMode,
        t: &Ty,
        parts: Vec<Place>,
        back: &mut Copied,
    ) -> Result<Place> {
        let rt = self.rty(t)?;
        if rt == RTy::unit() || !rt.is_runtime() {
            return Ok(self.empty_place());
        }
        let tuple = Place::local(self.temp(rt));
        let sid = self.type_id(rt).0;
        let values = parts.iter().cloned().map(Operand::Read).collect();
        self.emit(Stmt::Assign(tuple.clone(), Value::Struct(sid, values)));
        if mode == CMode::Mut {
            let fields = parts.into_iter().enumerate();
            back.extend(fields.map(|(i, p)| (p, tuple.clone().then(Proj::Field(i)))));
        }
        Ok(tuple)
    }

    // A by-value read of a borrowed tuple reconstructs its nested value.
    // Forwarding a loan instead passes the original leaf addresses.
    fn read_group(&mut self, parts: &[Bind], t: &Ty) -> Result<Option<Operand>> {
        let rt = self.rty(t)?;
        if !rt.is_runtime() {
            return Ok(None);
        }
        if parts.is_empty() {
            return Ok(Some(Operand::Unit));
        }
        let mut ops = vec![];
        for b in parts {
            match b {
                Bind::Place(p, _) => ops.push(Operand::Read(p.clone())),
                Bind::Group(bs, ty) => ops.extend(self.read_group(bs, ty)?),
                Bind::Erased(_) => {}
                _ => return Err(unsupported("a non-concrete leaf of a borrowed tuple")),
            }
        }
        let tmp = self.temp(rt);
        let sid = self.type_id(rt).0;
        self.emit(Stmt::Assign(Place::local(tmp), Value::Struct(sid, ops)));
        Ok(Some(Operand::Read(Place::local(tmp))))
    }

    /// The arguments that lend `place` in `mode`. A tuple is lent as its
    /// parts, however deep they lie: parts of one place, or places apart.
    fn lend_places(&mut self, mode: CMode, place: PlaceL, out: &mut Vec<Arg>) -> Result<()> {
        match place {
            PlaceL::Erased(_) => {}
            PlaceL::Group(bs, _) => {
                for b in bs {
                    self.lend_places(mode, b.as_place(), out)?;
                }
            }
            PlaceL::Split(ps, Ty::Tuple { elems, .. }) => {
                if elems.is_empty() {
                    // A forwarded unit parameter has no incoming slot.
                    let place = Place::local(self.temp(RTy::unit()));
                    self.emit(Stmt::Assign(place.clone(), Value::Use(Operand::Unit)));
                    out.push(lend(mode, place));
                }
                for (p, t) in ps.into_iter().zip(elems) {
                    if let Some(p) = p {
                        self.lend_places(mode, PlaceL::Whole(p, t), out)?;
                    }
                }
            }
            PlaceL::Whole(path, Ty::Tuple { elems, .. }) if !elems.is_empty() => {
                let mut i = 0;
                for t in elems {
                    if self.rty(&t)?.is_runtime() {
                        self.lend_places(
                            mode,
                            PlaceL::Whole(path.clone().then(Proj::Field(i)), t),
                            out,
                        )?;
                        i += 1;
                    }
                }
            }
            PlaceL::Whole(p, t) => {
                if self.rty(&t)?.is_runtime() {
                    out.push(lend(mode, p));
                }
            }
            _ => return Err(unsupported("a non-concrete leaf of a borrowed tuple")),
        }
        Ok(())
    }

    fn arg(&mut self, mode: CMode, t: &Ty, a: &CArg, out: &mut Vec<Arg>) -> Result<()> {
        match (mode, a) {
            (CMode::Val, CArg::Val { o }) => {
                let (o, moved) = self.operand_moved(o)?;
                if let Some(o) = o {
                    if moved && let Operand::Read(p) = o {
                        out.push(Arg::Moved(p));
                        return Ok(());
                    }
                    out.push(Arg::Value(o));
                }
            }
            // the value that a `drop` ends, which it takes by its place
            (
                CMode::Mut,
                CArg::Val {
                    o: c::Operand::Move { p },
                },
            ) => {
                let place = self.place(p)?;
                self.lend_places(mode, place, out)?;
            }
            (CMode::Shr, CArg::Group { ps, .. } | CArg::Shrs { ps })
            | (CMode::Mut, CArg::Muts { ps, .. }) => {
                for p in ps {
                    let place = self.place(p)?;
                    self.lend_places(mode, place, out)?;
                }
            }
            (CMode::Shr | CMode::Mut, CArg::Shr { p } | CArg::Mut { p }) => {
                match (t, self.place(p)?) {
                    // the empty tuple has no part to lend
                    (Ty::Tuple { elems, .. }, _) if elems.is_empty() => {}
                    (_, PlaceL::Payload(..) | PlaceL::DynPayload(..)) => {
                        return Err(unsupported("lending a payload"));
                    }
                    (_, PlaceL::Dyn(..)) => {
                        return Err(unsupported("lending a place of a generic type"));
                    }
                    (_, place) => self.lend_places(mode, place, out)?,
                }
            }
            _ => {
                return Err(unsupported(
                    "an argument of another mode than its parameter",
                ));
            }
        }
        Ok(())
    }

    /// The target is the `abort` intrinsic (`Intrinsic::Abort`).
    fn aborts(&mut self, f: &c::Target) -> bool {
        matches!(&f.callee, Callee::Fn { g }
            if self.read_sig(g).is_some_and(|s| s.intrinsic == Some(c::Intrinsic::Abort)))
    }

    // Live erasure tracks the signatures a call reads. Inspect only a
    // body in the immutable checked prefix, so no client edit can change
    // what was inlined without changing that prefix as well.
    fn forwards_move(&self, g: &str) -> bool {
        let Some((i, Some(slot))) = self.cx.functions.positions(g) else {
            return false;
        };
        let lib = self.cx.prebuilt;
        if i >= lib.fns || slot >= lib.bodies {
            return false;
        }
        let p = self.cx.p;
        let sig = &p.fns[i].1;
        if sig.type_params.len() != 2 || sig.params.len() != 1 {
            return false;
        }
        let body = p.bodies.read(slot);
        let Some(inner) = forwarded_move(sig, &body) else {
            return false;
        };
        self.cx.fn_id(inner).is_some_and(|j| {
            j < lib.fns
                && !p.fns[j].1.erased
                && p.fns[j].1.intrinsic
                    == Some(c::Intrinsic::Mem {
                        op: c::MemOp::Coerce,
                    })
        })
    }

    /// The call's value, or nothing for a call of an erased function.
    fn call(&mut self, f: &c::Target, args: &[CArg]) -> Result<Option<Value>> {
        // An erased member has no table slot. Its declaration settles
        // this even when the receiver is still abstract, before either
        // ABI looks up an implementation.
        if let Callee::Member { r#trait, m, .. } = &f.callee
            && trait_decl(self.cx, r#trait)?
                .members
                .iter()
                .any(|(name, sig)| name == m && sig.erased)
        {
            return Ok(None);
        }
        if let Some(v) = self.call_shared(f, args, None)? {
            return Ok(Some(v));
        }
        let Some(f) = self.resolve(f)? else {
            return Ok(None);
        };
        // A library call that only moves its argument is the copy itself,
        // with no shared body to call.
        if f.types.len() == 2 && args.len() == 1 && self.forwards_move(&f.g) {
            return self.representation(&f.types, args, None).map(Some);
        }
        if self.cx.shares(&f.g, &f.sig, &f.types, &f.evs) {
            let sig = shared_sig(self.cx, Some(f.sig))?;
            return self
                .call_shared_fn(&f.g, &sig, &f.types, &f.evs, args, None)
                .map(Some);
        }
        let sig = self.signature_at(&f)?;
        let Called {
            g,
            types,
            evs,
            sig: declared,
        } = f;
        if sig.intrinsic == Some(c::Intrinsic::Drop) {
            return self.drop_call(&types, args, &sig.ret).map(Some);
        }
        if matches!(
            sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::Common | c::MemOp::Transmute | c::MemOp::Coerce | c::MemOp::Zeroed,
            })
        ) {
            return self.representation(&types, args, None).map(Some);
        }
        if sig.intrinsic
            == Some(c::Intrinsic::Mem {
                op: c::MemOp::SameType,
            })
        {
            let [a, b] = types.as_slice() else {
                return Err(unsupported("a type comparison needs two types"));
            };
            // Compare the very keys used by the logic. Comparing the
            // IR types loses nominal identity, and comparing unmodified
            // Core types would also compare implementation evidence.
            let key = |ty: &Ty| {
                if !c::typeid::typed_by(&|_| false, ty) {
                    return Err(unsupported("a type without a closed key"));
                }
                c::typeid::type_id_of(&|x| c::tree::var(x), ty)
                    .ok_or_else(|| unsupported("a type without a key"))
            };
            return Ok(Some(Value::Use(Operand::Bool(key(a)? == key(b)?))));
        }
        // `size_of<T>()`, `align_of<T>()` (`mach.value`): constants of `T`'s
        // layout; a type with no runtime part has size 0 and alignment 1.
        if let Some(c::Intrinsic::Mem {
            op: op @ (c::MemOp::SizeOf | c::MemOp::AlignOf | c::MemOp::ViewStride),
        }) = sig.intrinsic
        {
            let [t] = types.as_slice() else {
                return Err(unsupported("a layout query without its type"));
            };
            let elem = if op == c::MemOp::SizeOf {
                None
            } else {
                shared::view_element(t)
            };
            if op == c::MemOp::ViewStride && elem.is_none() {
                return Ok(Some(Value::Use(self.cx.usize_const(1))));
            }
            let size = op != c::MemOp::AlignOf;
            let rt = self.rty(elem.as_ref().unwrap_or(t))?;
            if !rt.is_runtime() {
                return Ok(Some(Value::Use(self.cx.usize_const(if size {
                    0
                } else {
                    1
                }))));
            }
            let id = self.type_id(rt);
            return Ok(Some(Value::Use(if size {
                Operand::SizeOf(id)
            } else {
                Operand::AlignOf(id)
            })));
        }
        let (args, back) = self.call_args(&declared, &sig, args)?;
        if !back.is_empty() {
            let result = result_rty(self.cx, &sig.ret)?;
            let value = self.temp(result);
            let call = Value::Call(self.callee(&g, types, evs)?, args);
            self.emit(Stmt::Assign(Place::local(value), call));
            for (to, from) in back {
                self.emit(Stmt::Assign(to, Value::Use(Operand::Read(from))));
            }
            return Ok(Some(Value::Use(Operand::Read(Place::local(value)))));
        }
        if let Some(i) = sig.intrinsic {
            let ins: Vec<Ty> = sig.params.iter().map(|q| q.1.1.clone()).collect();
            return self.intrinsic(i, &ins, &sig.ret, args).map(Some);
        }
        Ok(Some(Value::Call(self.callee(&g, types, evs)?, args)))
    }

    /// `drop<T>(move p)` at a concrete `T` (`core.ctx.drop`): a call of
    /// `T`'s drop glue on `p`, or nothing for a type with no cleanup. The
    /// `drop` of a type that is `Discard` is the same call, with arguments
    /// after `p` that lend nothing and a result `ret` that gives nothing.
    fn drop_call(&mut self, types: &[Ty], args: &[CArg], ret: &c::FnResult) -> Result<Value> {
        let value = self.drop_value(types, args)?;
        self.drop_result(value, ret)
    }

    fn drop_result(&mut self, value: Value, ret: &c::FnResult) -> Result<Value> {
        let c::FnResult::Owned { ty } = ret else {
            return Err(unsupported("a drop that yields a place"));
        };
        let rt = self.rty(ty)?;
        let units = match ty {
            Ty::Tuple { elems, .. } if !elems.is_empty() => elems.len(),
            _ => return Ok(value),
        };
        let done = self.temp(RTy::unit());
        self.emit(Stmt::Assign(Place::local(done), value));
        let sid = self.type_id(rt).0;
        Ok(Value::Struct(sid, vec![Operand::Unit; units]))
    }

    fn drop_value(&mut self, types: &[Ty], args: &[CArg]) -> Result<Value> {
        let (
            [t],
            [
                CArg::Val {
                    o: c::Operand::Move { p },
                },
                ..,
            ],
        ) = (types, args)
        else {
            return Err(unsupported("a drop of something other than a moved place"));
        };
        if !self.cleanup(t)? {
            return Ok(Value::Use(Operand::Unit));
        }
        let PlaceL::Whole(place, _) = self.place(p)? else {
            return Err(unsupported("a drop of a place that is not whole"));
        };
        let glue = self.glue(t)?;
        Ok(Value::Call(glue, vec![Arg::Mutable(place)]))
    }

    /// A value of the closed type `t` has something to do at its end: it
    /// has run-time content and is not plain (`core.ctx.drop`).
    fn cleanup(&self, t: &Ty) -> Result<bool> {
        Ok(self.rty(t)?.is_runtime() && !self.cx.plain(t))
    }

    /// The instance of the drop glue of the closed type `t`.
    fn glue(&mut self, t: &Ty) -> Result<usize> {
        let key = InstanceKey::Glue(self.cx.closed_type(t, &[])?);
        Ok(self.callee_id(super::GLUE, vec![t.clone()], vec![], key))
    }

    /// Visit each element in order without unrolling the array.
    fn array_loop(
        &mut self,
        n: u64,
        each: impl FnOnce(&mut Self, LocalId) -> Result<StmtId>,
    ) -> Result<StmtId> {
        let word = self.cx.usize_rty();
        let cx = self.cx;
        let word_const = |v: u64| cx.usize_const(v);
        let i = self.temp(word);
        let init = self.emit(Stmt::Assign(Place::local(i), Value::Use(word_const(0))));
        let done = self.temp(RTy::bool());
        let test = self.emit(Stmt::Assign(
            Place::local(done),
            Value::Prim(
                Op::Eq,
                Overflow::Checked,
                Operand::Read(Place::local(i)),
                word_const(n),
            ),
        ));
        let label = self.next_label;
        self.next_label += 1;
        let brk = self.emit(Stmt::Break(label));
        let stay = self.emit(Stmt::Block(vec![]));
        let exit = self.emit(Stmt::If(Operand::Read(Place::local(done)), brk, stay));
        let work = each(self, i)?;
        // `i < n`, so `i + 1` fits.
        let step = self.emit(Stmt::Assign(
            Place::local(i),
            Value::Prim(
                Op::Add,
                Overflow::Proved,
                Operand::Read(Place::local(i)),
                word_const(1),
            ),
        ));
        let body = self.emit(Stmt::Block(vec![test, exit, work, step]));
        let looped = self.emit(Stmt::Loop(label, body));
        Ok(self.emit(Stmt::Block(vec![init, looped])))
    }

    /// The glue's work on the value at `p`, of the closed type `t` that has
    /// cleanup: its `Drop` implementation's function, which ends what of the
    /// value is left (`core.check.drop-def`); else the glue of each field or
    /// element that has cleanup, in order; for an enum, that of the fields of
    /// the variant it holds.
    fn glue_body(&mut self, p: Place, t: &Ty) -> Result<StmtId> {
        let unit = self.type_id(RTy::unit());
        let call = |fx: &mut Self, f: usize, q: Place| {
            let u = fx.new_local(&format!("$u{}", fx.locals.len()), fx.types[unit.0]);
            fx.emit(Stmt::Assign(
                Place::local(u),
                Value::Call(f, vec![Arg::Mutable(q)]),
            ))
        };
        let parts = |fx: &mut Self, p: &Place, ts: &[Ty], proj: &dyn Fn(usize) -> Proj| {
            let rts = ts.iter().map(|u| fx.rty(u)).collect::<Result<Vec<_>>>()?;
            let mut out = vec![];
            for (i, u) in ts.iter().enumerate() {
                if fx.cleanup(u)? {
                    let mut q = p.clone();
                    q.path.push(proj(runtime_position(&rts, i)));
                    let g = fx.glue(u)?;
                    out.push((g, q));
                }
            }
            Ok::<_, crate::Error>(out)
        };
        if let (
            Some(f),
            Ty::Named {
                name,
                args,
                evidence,
                ..
            },
        ) = (self.cx.drop_fn(t), t)
        {
            let declared = self.cx.type_params_of(name);
            return self.own_drop(p, f, declared, args, &evidence.0);
        }
        if let Ty::Array { elem, len } = t {
            // Each element's glue, first to last, in a loop over the index.
            let n = super::ty::number(len)?;
            let g = self.glue(elem)?;
            return self.array_loop(n, |fx, i| Ok(call(fx, g, p.element(Index::Local(i)))));
        }
        let calls = match t {
            Ty::Tuple { elems, .. } => parts(self, &p, elems, &Proj::Field)?,
            Ty::Any { body, .. } => {
                parts(self, &p, std::slice::from_ref(body.as_ref()), &Proj::Field)?
            }
            Ty::Named { .. } if declared(&self.cx.p.structs, named(t)).is_some() => {
                let fs: Vec<Ty> = self.cx.struct_fields(t)?.into_iter().map(|f| f.1).collect();
                parts(self, &p, &fs, &Proj::Field)?
            }
            Ty::Named { .. } => {
                let mut arms = vec![];
                for (vi, (_, ts)) in self.cx.enum_variants(t)?.into_iter().enumerate() {
                    let inner =
                        parts(self, &p, &ts, &|field| Proj::Payload { variant: vi, field })?;
                    let stmts = inner.into_iter().map(|(g, q)| call(self, g, q)).collect();
                    let body = self.emit(Stmt::Block(stmts));
                    arms.push(Arm {
                        variant: vi,
                        binds: vec![],
                        body,
                    });
                }
                return Ok(self.emit(Stmt::CasePlace(p, arms)));
            }
            _ => return Err(unsupported("the drop of a value of this type")),
        };
        let stmts = calls.into_iter().map(|(g, q)| call(self, g, q)).collect();
        Ok(self.emit(Stmt::Block(stmts)))
    }

    /// The call that ends the value at `p` by `f`, the `drop` of its type, at
    /// the type's own parameters `own`, its arguments and its evidence.
    /// Nothing calls the glue of a type whose `drop` borrows or gives
    /// something (`values.drop.discard`), so that has no work.
    fn own_drop(
        &mut self,
        p: Place,
        f: &str,
        own: &[c::TyParam],
        args: &[Ty],
        held: &[c::Ev],
    ) -> Result<StmtId> {
        let sig = self
            .read_sig(f)
            .ok_or_else(|| unsupported("a call of a function the program does not declare"))?;
        // the evidence the type holds, and the built-in one for a bound `Drop`
        // that only its `drop` has (`core.check.drop-def`)
        let mut held = held.iter().cloned();
        let mut evs = vec![];
        for (at, (q, t)) in sig.type_params.iter().zip(args).enumerate() {
            let declared = own.get(at).map_or(0, |p| p.bounds.len());
            evs.extend(held.by_ref().take(declared));
            evs.extend((declared..q.bounds.len()).map(|_| c::kernel::discard_ev(t.clone())));
        }
        let s = bind(&sig.type_params, args)?;
        let es = c::kernel::evidence_for(&sig.type_params, &evs);
        let closed = close_sig_ev(self.cx, &sig, &s, &es, &self.scope);
        // Rust has each permission that such a drop asks for
        let by_rust = || self.cx.rust.and_then(|_| rust::drops(&closed));
        let Some(given) = drops_freely(&closed).or_else(by_rust) else {
            return Ok(self.emit(Stmt::Block(vec![])));
        };
        let ret = self.rty(given)?;
        let mut args_of = vec![];
        let ended = (0, Bind::Place(p, self_ty(&closed)?));
        let lent = closed.params.iter().enumerate().skip(1);
        let lent = lent.map(|(i, (_, (_, t)))| match partless(t) {
            true => Ok((i, nothing(t))),
            // it has no bytes, so nothing has to be written there
            false => {
                let rt = self.rty(t)?;
                let none = self.new_local(&format!("$lent{i}"), rt);
                Ok((i, Bind::Place(Place::local(none), t.clone())))
            }
        });
        let lent = lent.collect::<Result<Vec<_>>>()?;
        for (i, bind) in std::iter::once(ended).chain(lent) {
            let x = format!("$dropped{i}");
            self.names.insert(x.clone(), bind);
            let p = c::Place::Loc { x };
            args_of.push(match closed.params[i].1.0 {
                CMode::Shr => CArg::Shr { p },
                _ => CArg::Mut { p },
            });
        }
        let target = c::Target {
            callee: Callee::Fn { g: f.into() },
            types: args.to_vec().into(),
            indices: List::new(),
            evidence: evs.into(),
        };
        let start = self.stmts.len();
        let Some(v) = self.call(&target, &args_of)? else {
            return Err(unsupported("a drop with an erased function"));
        };
        let u = self.new_local(&format!("$u{}", self.locals.len()), ret);
        self.emit(Stmt::Assign(Place::local(u), v));
        let mut out = vec![];
        self.flush(start, &mut out);
        // the call alone, unless what it lends had to be made first
        Ok(match out.as_slice() {
            [one] => *one,
            _ => self.emit(Stmt::Block(out)),
        })
    }

    /// A total operation on an integer's bits or bytes (`ops.int.bit-methods`,
    /// `ops.int.rotate`, `ops.int.bytes`), on the unsigned value of the same
    /// bits: a count is the machine's; a rotation is two shifts joined by
    /// `|`; bytes are shifts and conversions to and from `u8`.
    fn bits_value(
        &mut self,
        i: c::Intrinsic,
        ins: &[Ty],
        ret: &Ty,
        operands: Vec<Operand>,
    ) -> Result<Value> {
        let int = match (i, ins, ret) {
            (
                c::Intrinsic::Bytes {
                    op: c::BytesOp::FromLe | c::BytesOp::FromBe,
                },
                _,
                r,
            ) => r,
            (_, [a, ..], _) => a,
            _ => return Err(unsupported("a primitive operation with the wrong operands")),
        };
        let Ty::Int {
            width: w, signed, ..
        } = *int
        else {
            return Err(unsupported("a primitive operation with the wrong operands"));
        };
        let unsigned = RTy::int(w, false);
        let u32c = |n: u32| Operand::U32(n);
        // `o` as the unsigned integer of its bits.
        let bits_of = |fx: &mut Self, o: Operand| -> Operand {
            if !signed {
                return o;
            }
            let to = fx.type_id(unsigned);
            let t = fx.temp(unsigned);
            fx.emit(Stmt::Assign(
                Place::local(t),
                Value::Convert(Overflow::Wrapping, o, to),
            ));
            Operand::Read(Place::local(t))
        };
        // The unsigned value `v` as the integer of the operation's type.
        let of_bits = |fx: &mut Self, v: Value| -> Value {
            if !signed {
                return v;
            }
            let t = fx.temp(unsigned);
            fx.emit(Stmt::Assign(Place::local(t), v));
            let to = fx.type_id(RTy::int(w, signed));
            Value::Convert(Overflow::Wrapping, Operand::Read(Place::local(t)), to)
        };
        let tmp = |fx: &mut Self, rt: RTy, v: Value| -> Operand {
            let t = fx.temp(rt);
            fx.emit(Stmt::Assign(Place::local(t), v));
            Operand::Read(Place::local(t))
        };
        let u8t = RTy::int(8, false);
        // The bytes of the unsigned `u`, least significant first.
        let to_bytes = |fx: &mut Self, u: Operand| -> Vec<Operand> {
            let to = fx.type_id(u8t);
            (0..w / 8)
                .map(|k| {
                    let s = tmp(
                        fx,
                        unsigned,
                        Value::Prim(Op::Shr, Overflow::Wrapping, u.clone(), u32c(8 * k)),
                    );
                    tmp(fx, u8t, Value::Convert(Overflow::Wrapping, s, to))
                })
                .collect()
        };
        // The unsigned value whose bytes, least significant first, are `bs`.
        let from_bytes = |fx: &mut Self, bs: Vec<Operand>| -> Value {
            let to = fx.type_id(unsigned);
            let mut acc: Option<Operand> = None;
            for (k, b) in bs.into_iter().enumerate() {
                let t = tmp(fx, unsigned, Value::Convert(Overflow::Wrapping, b, to));
                let s = tmp(
                    fx,
                    unsigned,
                    Value::Prim(Op::Shl, Overflow::Wrapping, t, u32c(8 * k as u32)),
                );
                acc = Some(match acc {
                    None => s,
                    Some(a) => tmp(
                        fx,
                        unsigned,
                        Value::Prim(Op::BitOr, Overflow::Checked, a, s),
                    ),
                });
            }
            Value::Use(acc.expect("an integer has a byte"))
        };
        let mut operands = operands.into_iter();
        let a = operands
            .next()
            .ok_or_else(|| unsupported("a primitive operation with the wrong operands"))?;
        Ok(match i {
            c::Intrinsic::Bits { op } => {
                let u = bits_of(self, a);
                match op {
                    c::BitsOp::CountOnes => Value::Count(CountOp::Ones, u),
                    c::BitsOp::CountZeros => {
                        let n = tmp(self, RTy::int(32, false), Value::Count(CountOp::Ones, u));
                        Value::Prim(Op::Sub, Overflow::Proved, u32c(w), n)
                    }
                    c::BitsOp::LeadingZeros => Value::Count(CountOp::LeadingZeros, u),
                    c::BitsOp::TrailingZeros => Value::Count(CountOp::TrailingZeros, u),
                    c::BitsOp::RotateLeft | c::BitsOp::RotateRight => {
                        let n = operands
                            .next()
                            .ok_or_else(|| unsupported("a rotation with no count"))?;
                        let u32t = RTy::int(32, false);
                        // `k = n % W` and `W - k`; shifts are exact, so a
                        // shift by `W` gives zero.
                        let k = tmp(
                            self,
                            u32t,
                            Value::Prim(Op::Mod, Overflow::Wrapping, n, u32c(w)),
                        );
                        let j = tmp(
                            self,
                            u32t,
                            Value::Prim(Op::Sub, Overflow::Proved, u32c(w), k.clone()),
                        );
                        let (first, second) = if op == c::BitsOp::RotateLeft {
                            (Op::Shl, Op::Shr)
                        } else {
                            (Op::Shr, Op::Shl)
                        };
                        let x = tmp(
                            self,
                            unsigned,
                            Value::Prim(first, Overflow::Wrapping, u.clone(), k),
                        );
                        let y = tmp(
                            self,
                            unsigned,
                            Value::Prim(second, Overflow::Wrapping, u, j),
                        );
                        of_bits(self, Value::Prim(Op::BitOr, Overflow::Checked, x, y))
                    }
                    c::BitsOp::SwapBytes => {
                        let mut bs = to_bytes(self, u);
                        bs.reverse();
                        let v = from_bytes(self, bs);
                        of_bits(self, v)
                    }
                }
            }
            c::Intrinsic::Bytes { op } => match op {
                c::BytesOp::ToLe | c::BytesOp::ToBe => {
                    let u = bits_of(self, a);
                    let mut bs = to_bytes(self, u);
                    if op == c::BytesOp::ToBe {
                        bs.reverse();
                    }
                    Value::Array(bs)
                }
                c::BytesOp::FromLe | c::BytesOp::FromBe => {
                    // The array in a temporary, read byte by byte.
                    let arr = RTy::array(u8t, u64::from(w / 8));
                    let t = self.temp(arr);
                    self.emit(Stmt::Assign(Place::local(t), Value::Use(a)));
                    let mut bs: Vec<Operand> = (0..u64::from(w / 8))
                        .map(|k| Operand::Read(Place::local(t).element(Index::Literal(k))))
                        .collect();
                    if op == c::BytesOp::FromBe {
                        bs.reverse();
                    }
                    let v = from_bytes(self, bs);
                    of_bits(self, v)
                }
            },
            _ => unreachable!("a bits or bytes operation"),
        })
    }

    /// A memory operation (RFC 0082 `mach.model`) at a concrete `T`
    /// (`Erase.memOp`): a load or store through the pointer, or a byte copy,
    /// move or set of `n` values' bytes. A `T` with no runtime part moves no
    /// data.
    fn mem_op(&mut self, op: c::MemOp, ins: &[Ty], os: Vec<Operand>) -> Result<Value> {
        let Some(Ty::Ptr { target }) = ins.first() else {
            return Err(unsupported("a memory operation without a pointer"));
        };
        let rt = self.rty(target)?;
        if !rt.is_runtime() {
            if let (c::MemOp::Offset, [p, _]) = (op, os.as_slice()) {
                return Ok(Value::Use(p.clone()));
            }
            return Ok(Value::Use(Operand::Unit));
        }
        let t = self.type_id(rt);
        let pointee = |o: &Operand| match o {
            Operand::Read(p) => Ok(p.clone().then(Proj::Deref)),
            _ => Err(unsupported(
                "a memory operation on a pointer that is not read from a place",
            )),
        };
        let bytes = |this: &mut Self, n: &Operand| {
            let b = this.temp(this.cx.usize_rty());
            this.emit(Stmt::Assign(
                Place::local(b),
                Value::Prim(Op::Mul, Overflow::Wrapping, n.clone(), Operand::SizeOf(t)),
            ));
            Operand::Read(Place::local(b))
        };
        use c::MemOp as M;
        match (op, os.as_slice()) {
            (M::Load | M::Take, [p]) => Ok(Value::Use(Operand::Read(pointee(p)?))),
            (M::Store, [p, v]) => {
                let dst = pointee(p)?;
                self.emit(Stmt::Assign(dst, Value::Use(v.clone())));
                Ok(Value::Use(Operand::Unit))
            }
            (M::Offset, [p, i]) => Ok(Value::Offset(p.clone(), bytes(self, i))),
            (M::Copy, [s, d, n]) => {
                let n = bytes(self, n);
                self.emit(Stmt::CopyBytes(d.clone(), s.clone(), n));
                Ok(Value::Use(Operand::Unit))
            }
            (M::Move, [s, d, n]) => {
                let n = bytes(self, n);
                self.emit(Stmt::MoveBytes(d.clone(), s.clone(), n));
                Ok(Value::Use(Operand::Unit))
            }
            (M::WriteBytes, [d, b, n]) => {
                let n = bytes(self, n);
                self.emit(Stmt::SetBytes(d.clone(), b.clone(), n));
                Ok(Value::Use(Operand::Unit))
            }
            _ => Err(unsupported("a memory operation with the wrong operands")),
        }
    }

    /// A block that an operation always gives: the pointer `p` alone, since
    /// its other parts have no run-time form.
    fn bare_block(&mut self, ret: &FnResult, p: Value) -> Result<Value> {
        let x = Place::local(self.temp(self.rty(block_pointer(ret)?)?));
        self.emit(Stmt::Assign(x.clone(), p));
        let rt = result_rty(self.cx, ret)?;
        Ok(Value::Struct(self.type_id(rt).0, vec![Operand::Read(x)]))
    }

    /// The order that a type is (`Erase.orderOf`, `mach.atomic`).
    fn order_of(&self, t: &Ty) -> Result<c::Order> {
        let Ty::Named { name, .. } = t else {
            return Err(unsupported("an atomic step whose order is not known"));
        };
        declared(&self.cx.p.structs, name)
            .and_then(|d| d.order)
            .ok_or_else(|| unsupported("an atomic step whose order is not one"))
    }

    /// An atomic step (`Erase.atomicStep`, `mach.atomic`) at the types `ins`
    /// of its parameters. The first arguments are the pointer and the values;
    /// its orders are types, and nothing after them has a run-time part. A
    /// `relaxed` fence does nothing.
    fn atomic_step(
        &mut self,
        op: c::AtomicOp,
        ins: &[Ty],
        ret: &FnResult,
        args: Vec<Arg>,
    ) -> Result<Value> {
        use c::{AtomicOp as A, Order as O};
        let first = op.places() + op.values();
        let orders = (ins.iter().skip(first).take(op.orders()))
            .map(|t| self.order_of(t))
            .collect::<Result<Vec<_>>>()?;
        let Some(&order) = orders.first() else {
            return Err(unsupported("an atomic step without its order"));
        };
        if op == A::Fence {
            if order != O::Relaxed {
                self.emit(Stmt::Fence(order));
            }
            return self.atomic_result(ret, vec![]);
        }
        let Some(Ty::Ptr { target }) = ins.first() else {
            return Err(unsupported("an atomic step without its place"));
        };
        let known = match &**target {
            Ty::Int { width, .. } => *width <= 64,
            Ty::Bool => !matches!(op, A::Add | A::Sub | A::Min | A::Max),
            Ty::Ptr { .. } => matches!(op, A::Load | A::Store | A::Swap | A::CompareExchange),
            _ => false,
        };
        if !known {
            return Err(unsupported("an atomic step on a value of this type"));
        }
        // a load leaves nothing, and a store takes nothing
        let loads = |o: &O| !matches!(o, O::Release | O::AcqRel);
        let fits = match op {
            A::Load => loads(&order),
            A::Store => !matches!(order, O::Acquire | O::AcqRel),
            A::CompareExchange => orders[1..].iter().all(loads),
            _ => true,
        };
        if !fits {
            return Err(unsupported("an atomic step that has no such order"));
        }
        let mut operands = (args.into_iter().take(first))
            .map(|a| match a {
                Arg::Value(o) => Ok(o),
                Arg::Moved(p) => Ok(Operand::Read(p)),
                _ => Err(unsupported("an atomic step on a borrowed place")),
            })
            .collect::<Result<Vec<_>>>()?
            .into_iter();
        let Some(Operand::Read(p)) = operands.next() else {
            return Err(unsupported(
                "an atomic step on a pointer that is not read from a place",
            ));
        };
        let at = p.then(Proj::Deref);
        let value = operands.next();
        if op == A::Store {
            self.emit(Stmt::Atomic {
                op,
                order,
                old: None,
                at,
                value,
            });
            return self.atomic_result(ret, vec![]);
        }
        let old = Place::local(self.temp(self.rty(target)?));
        if let (A::CompareExchange, [_, failed], Some(expected), Some(new)) =
            (op, orders.as_slice(), value.clone(), operands.next())
        {
            let done = Place::local(self.temp(RTy::bool()));
            self.emit(Stmt::CompareExchange {
                order,
                failed: *failed,
                done: done.clone(),
                old: old.clone(),
                at,
                expected,
                new,
            });
            return self.atomic_result(ret, vec![Operand::Read(done), Operand::Read(old)]);
        }
        self.emit(Stmt::Atomic {
            op,
            order,
            old: Some(old.clone()),
            at,
            value,
        });
        self.atomic_result(ret, vec![Operand::Read(old)])
    }

    /// What an atomic step gives: `parts` are the parts of `ret` that have a
    /// run-time form.
    fn atomic_result(&mut self, ret: &FnResult, parts: Vec<Operand>) -> Result<Value> {
        if parts.is_empty() {
            return Ok(Value::Use(Operand::Unit));
        }
        let rt = result_rty(self.cx, ret)?;
        match (&*rt, parts.as_slice()) {
            (RTyKind::Tuple(_), _) => Ok(Value::Struct(self.type_id(rt).0, parts)),
            (_, [o]) => Ok(Value::Use(o.clone())),
            _ => Err(unsupported("an atomic step with the wrong result")),
        }
    }

    /// A primitive operation: its runtime arguments are its operands, and
    /// its proofs, if any, are erased already (`core.check.prim`).
    /// Mark the storage of a `static mut` as held, giving whether it was
    /// free, or as free again (`static.mut.handle`). Each is one atomic step,
    /// since other threads may use the static (`static.mut.shared`). `mark`
    /// is the place of the mark (`Erase.markStatic`).
    fn mark_static(&mut self, op: c::MemOp, mark: Place, ret: &FnResult) -> Result<Value> {
        if op == c::MemOp::StaticUnmark {
            self.emit(Stmt::Atomic {
                op: AtomicOp::Store,
                order: Order::Release,
                old: None,
                at: mark,
                value: Some(Operand::Bool(false)),
            });
            return Ok(Value::Use(Operand::Unit));
        }
        let held = Place::local(self.temp(RTy::bool()));
        self.emit(Stmt::Atomic {
            op: AtomicOp::Swap,
            order: Order::Acquire,
            old: Some(held.clone()),
            at: mark,
            value: Some(Operand::Bool(true)),
        });
        let free = Place::local(self.temp(RTy::bool()));
        self.emit(Stmt::Assign(free.clone(), Value::Not(Operand::Read(held))));
        let rt = result_rty(self.cx, ret)?;
        Ok(Value::Struct(self.type_id(rt).0, vec![Operand::Read(free)]))
    }

    fn intrinsic(
        &mut self,
        i: c::Intrinsic,
        ins: &[Ty],
        ret: &FnResult,
        args: Vec<Arg>,
    ) -> Result<Value> {
        if let c::Intrinsic::Atomic { op } = i {
            return self.atomic_step(op, ins, ret, args);
        }
        if let c::Intrinsic::Mem {
            op: c::MemOp::LeaveInline | c::MemOp::SliceBound,
        } = i
        {
            return Ok(Value::Use(Operand::Unit));
        }
        if let c::Intrinsic::Mem {
            op: c::MemOp::EnterInline,
        } = i
        {
            let ([ty], args) = (ins, args.as_slice()) else {
                return Err(unsupported("a mem block operation without its place"));
            };
            // a place without bytes is not passed
            let [Arg::Mutable(place)] = args else {
                return self.bare_block(ret, Value::EmptyPtr);
            };
            let whole = RTy::ptr(self.rty(ty)?);
            let whole = Place::local(self.temp(whole));
            self.emit(Stmt::Assign(whole.clone(), Value::Address(place.clone())));
            let bytes = self.type_id(shared::byte_ptr());
            return self.bare_block(ret, Value::PointerCast(Operand::Read(whole), bytes));
        }
        if let c::Intrinsic::Mem {
            op: op @ (c::MemOp::StaticMark | c::MemOp::StaticStorage | c::MemOp::StaticUnmark),
        } = i
        {
            let ([place_ty, ..], [Arg::Shared(place)]) = (ins, args.as_slice()) else {
                return Err(unsupported("a step on a static mut without its place"));
            };
            // The key has no run-time part, and a stored type may have none.
            let fields = self.cx.struct_fields(place_ty)?;
            let [_, (_, storage), _] = fields.as_slice() else {
                return Err(unsupported("an invalid static mut"));
            };
            let stored = self.rty(storage)?.is_runtime();
            let part = |i| place.clone().field(i).then(FULL);
            if op == c::MemOp::StaticStorage {
                let address = if stored {
                    Value::Address(part(0))
                } else {
                    Value::EmptyPtr
                };
                return self.bare_block(ret, address);
            }
            return self.mark_static(op, part(usize::from(stored)), ret);
        }
        if let c::Intrinsic::Mem {
            op: c::MemOp::CellAt,
        } = i
        {
            let ([Arg::Shared(place)], FnResult::Owned { ty }) = (args.as_slice(), ret) else {
                return Err(unsupported("a cell's address without its place"));
            };
            let Ty::Ptr { target } = ty else {
                return Err(unsupported("a cell's address of another type"));
            };
            return Ok(if self.rty(target)?.is_runtime() {
                Value::Address(place.clone().field(0))
            } else {
                Value::EmptyPtr
            });
        }
        if matches!(
            i,
            c::Intrinsic::Mem {
                op: c::MemOp::PtrAddress
            }
        ) && let [Arg::Shared(place)] = args.as_slice()
        {
            let ptr = Place::local(self.temp(shared::byte_ptr()));
            self.emit(Stmt::Assign(ptr.clone(), Value::SliceData(place.clone())));
            return Ok(Value::PointerAddress(Operand::Read(ptr)));
        }
        let operands = args
            .into_iter()
            .map(|a| match a {
                Arg::Value(o) => Ok(o),
                Arg::Moved(p) => Ok(Operand::Read(p)),
                _ => Err(unsupported("a primitive operation on a borrowed place")),
            })
            .collect::<Result<Vec<_>>>()?;
        if let c::Intrinsic::Mem {
            op: c::MemOp::InlineBytes | c::MemOp::InlineBlock,
        } = i
        {
            let [p] = operands.as_slice() else {
                return Err(unsupported("a mem block operation without its pointer"));
            };
            let to = self.rty(block_pointer(ret)?)?;
            let to = self.type_id(to);
            return self.bare_block(ret, Value::PointerCast(p.clone(), to));
        }
        if let c::Intrinsic::Mem {
            op: op @ (c::MemOp::CellNew | c::MemOp::CellInto),
        } = i
        {
            let ([given], FnResult::Owned { ty }) = (ins, ret) else {
                return Err(unsupported("a cell operation without its value"));
            };
            let rt = self.rty(ty)?;
            if !rt.is_runtime() {
                return Ok(Value::Use(Operand::Unit));
            }
            if op == c::MemOp::CellNew {
                return Ok(Value::Struct(self.type_id(rt).0, operands));
            }
            let [o] = operands.as_slice() else {
                return Err(unsupported("a cell operation without its value"));
            };
            let whole = Place::local(self.temp(self.rty(given)?));
            self.emit(Stmt::Assign(whole.clone(), Value::Use(o.clone())));
            return Ok(Value::Use(Operand::Read(whole.field(0))));
        }
        if let c::Intrinsic::Mem { op } = i {
            if op == c::MemOp::ReserveSystem {
                let ([n, al], FnResult::Owned { ty }) = (operands.as_slice(), ret) else {
                    return Err(unsupported("invalid System allocation"));
                };
                let variants = self.cx.enum_variants(ty)?;
                let some = variants
                    .iter()
                    .position(|(v, _)| v == "Some")
                    .ok_or_else(|| unsupported("missing Some"))?;
                let none = variants
                    .iter()
                    .position(|(v, _)| v == "None")
                    .ok_or_else(|| unsupported("missing None"))?;
                let [tuple @ Ty::Tuple { elems, .. }] = variants[some].1.as_slice() else {
                    return Err(unsupported("invalid System allocation payload"));
                };
                let ptr = elems
                    .iter()
                    .find(|t| matches!(t, Ty::Ptr { .. }))
                    .ok_or_else(|| unsupported("a block without its pointer"))?;
                let p = self.temp(self.rty(ptr)?);
                self.emit(Stmt::Assign(
                    Place::local(p),
                    Value::TryAlloc(n.clone(), al.clone()),
                ));
                let failed = self.temp(RTy::bool());
                let read = |id| Operand::Read(Place::local(id));
                self.emit(Stmt::Assign(Place::local(failed), Value::IsNull(read(p))));
                let rt = self.rty(tuple)?;
                let data = self.temp(rt);
                let payload = Value::Struct(self.type_id(rt).0, vec![read(p)]);
                self.emit(Stmt::Assign(Place::local(data), payload));
                let rt = self.rty(ty)?;
                let result = self.temp(rt);
                let option = self.type_id(rt).0;
                let failure = self.emit(Stmt::Assign(
                    Place::local(result),
                    Value::Enum(option, none, vec![]),
                ));
                let success = self.emit(Stmt::Assign(
                    Place::local(result),
                    Value::Enum(option, some, vec![read(data)]),
                ));
                self.branch_arms.extend([failure.0, success.0]);
                self.emit(Stmt::If(read(failed), failure, success));
                return Ok(Value::Use(read(result)));
            }
            if op == c::MemOp::ReturnSystem {
                let [p] = operands.as_slice() else {
                    return Err(unsupported("invalid System deallocation"));
                };
                self.emit(Stmt::Free(p.clone()));
                return Ok(Value::Use(Operand::Unit));
            }
            if op == c::MemOp::FreshEmpty {
                return self.bare_block(ret, Value::EmptyPtr);
            }
            if matches!(
                op,
                c::MemOp::TagSet | c::MemOp::TagClear | c::MemOp::TagBits
            ) {
                return self.tag_static(op, ins, ret, &operands);
            }
            if op == c::MemOp::PtrAddress {
                let [p] = operands.as_slice() else {
                    return Err(unsupported("invalid pointer address"));
                };
                return Ok(Value::PointerAddress(p.clone()));
            }
            if op == c::MemOp::PtrCast {
                let ([p], FnResult::Owned { ty }) = (operands.as_slice(), ret) else {
                    return Err(unsupported("invalid pointer cast"));
                };
                let rt = self.rty(ty)?;
                return Ok(Value::PointerCast(p.clone(), self.type_id(rt)));
            }
            let value = self.mem_op(op, ins, operands)?;
            // A load or take through a Corp's Share gives the Share back
            // beside the value (`corp.trait`): a tuple whose other parts
            // erase. One that gives just the value has the type that the
            // pointer leads to, which may be a tuple too.
            if let (
                c::MemOp::Load | c::MemOp::Take,
                FnResult::Owned {
                    ty: ty @ Ty::Tuple { elems, .. },
                },
            ) = (op, ret)
                && !matches!(ins.first(), Some(Ty::Ptr { target }) if **target == *ty)
            {
                let rt = result_rty(self.cx, ret)?;
                let Some(first) = elems.first() else {
                    return Err(unsupported("a load without its value"));
                };
                let mut ops = vec![];
                if self.rty(first)?.is_runtime() {
                    let x = self.temp(self.rty(first)?);
                    self.emit(Stmt::Assign(Place::local(x), value));
                    ops.push(Operand::Read(Place::local(x)));
                }
                for e in &elems[1..] {
                    if self.rty(e)?.is_runtime() {
                        return Err(unsupported("a load that gives back a run-time value"));
                    }
                }
                return Ok(Value::Struct(self.type_id(rt).0, ops));
            }
            return Ok(value);
        }
        if matches!(i, c::Intrinsic::Bits { .. } | c::Intrinsic::Bytes { .. }) {
            let FnResult::Owned { ty: r } = ret else {
                return Err(unsupported("a primitive operation that returns places"));
            };
            return self.bits_value(i, ins, r, operands);
        }
        // An overflowing operation (`core.check.prim`) gives the pair of its
        // wrapped result and whether the exact one did not fit: two machine
        // operations, `Wrapping` and `Flag`, into temporaries.
        let overflowing = matches!(
            i,
            c::Intrinsic::Arith {
                mode: c::OpMode::Overflowing,
                ..
            } | c::Intrinsic::Neg {
                mode: c::OpMode::Overflowing
            } | c::Intrinsic::Convert {
                mode: c::OpMode::Overflowing
            }
        );
        let rt = result_rty(self.cx, ret)?;
        let (value_ty, pair) = match (overflowing, &*rt) {
            (false, _) => (rt, None),
            (true, RTyKind::Tuple(ts)) if ts.len() == 2 => (ts[0], Some(rt)),
            (true, _) => {
                return Err(unsupported(
                    "an overflowing operation without a pair result",
                ));
            }
        };
        let mode = |m: c::OpMode, flag: bool| match (m, flag) {
            (c::OpMode::Proved, _) => Overflow::Proved,
            (_, true) => Overflow::Flag,
            _ => Overflow::Wrapping,
        };
        let to = self.type_id(value_ty);
        let op = |flag: bool| -> Result<Value> {
            Ok(match (i, operands.as_slice()) {
                (c::Intrinsic::Arith { op, mode: m }, [a, b]) => {
                    let (op, m) = match op {
                        c::ArithOp::Add => (Op::Add, mode(m, flag)),
                        c::ArithOp::Sub => (Op::Sub, mode(m, flag)),
                        c::ArithOp::Mul => (Op::Mul, mode(m, flag)),
                        c::ArithOp::Div => (Op::Div, mode(m, flag)),
                        c::ArithOp::Rem => (Op::Mod, mode(m, flag)),
                        c::ArithOp::Shl => (Op::Shl, mode(m, flag)),
                        c::ArithOp::Shr => (Op::Shr, mode(m, flag)),
                        // Bitwise operations never leave their type: the IR
                        // gives them no mode.
                        c::ArithOp::And => (Op::BitAnd, Overflow::Checked),
                        c::ArithOp::Or => (Op::BitOr, Overflow::Checked),
                        c::ArithOp::Xor => (Op::BitXor, Overflow::Checked),
                    };
                    Value::Prim(op, m, a.clone(), b.clone())
                }
                (c::Intrinsic::Cmp { op }, [a, b]) => {
                    let op = match op {
                        c::CmpOp::Eq => Op::Eq,
                        c::CmpOp::Ne => Op::Ne,
                        c::CmpOp::Lt => Op::Lt,
                        c::CmpOp::Le => Op::Le,
                        c::CmpOp::Gt => Op::Gt,
                        c::CmpOp::Ge => Op::Ge,
                    };
                    Value::Prim(op, Overflow::Checked, a.clone(), b.clone())
                }
                (c::Intrinsic::CharFrom | c::Intrinsic::CharCode, [a]) => {
                    Value::CharConversion(a.clone())
                }
                (c::Intrinsic::FloatBits, [a]) => Value::FloatBitConversion(a.clone()),
                (c::Intrinsic::Not, [a]) => Value::Not(a.clone()),
                (c::Intrinsic::Neg { mode: m }, [a]) => Value::Neg(mode(m, flag), a.clone()),
                // `drop<T>` (`core.ctx.drop`) at the type erasure
                // instantiates: the drop glue of that type. The core has no
                // type that implements `Drop` yet, so the glue of every type
                // is empty and the drop is no operation.
                (c::Intrinsic::Drop, [_]) => Value::Use(Operand::Unit),
                (c::Intrinsic::Convert { mode: m }, [a]) => {
                    Value::Convert(mode(m, flag), a.clone(), to)
                }
                _ => return Err(unsupported("a primitive operation with the wrong operands")),
            })
        };
        let Some(pair) = pair else {
            return op(false);
        };
        let (value, flag) = (op(false)?, op(true)?);
        let v = self.temp(value_ty);
        self.emit(Stmt::Assign(Place::local(v), value));
        let f = self.temp(RTy::bool());
        self.emit(Stmt::Assign(Place::local(f), flag));
        Ok(Value::Struct(
            self.type_id(pair).0,
            vec![
                Operand::Read(Place::local(v)),
                Operand::Read(Place::local(f)),
            ],
        ))
    }

    // ---- assignment ----

    /// The one value of a type whose values exist only in checking: the
    /// result of an erased call. Its runtime parts, if any, are all `()`
    /// or aggregates of them (`fn.erase`: an erased function returns only
    /// Phantom values).
    fn zero(&mut self, t: &Ty) -> Result<Option<Value>> {
        let rt = self.rty(t)?;
        Ok(match &*rt {
            RTyKind::Erased => None,
            RTyKind::Tuple(ts) if ts.is_empty() => Some(Value::Use(Operand::Unit)),
            RTyKind::Tuple(_) => {
                let Ty::Tuple { elems, .. } = t else {
                    return Err(unsupported("an erased call with a runtime result"));
                };
                Some(Value::Struct(self.type_id(rt).0, self.zero_parts(elems)?))
            }
            RTyKind::Named { .. } if declared(&self.cx.p.structs, named(t)).is_some() => {
                let fields: Vec<Ty> = self.cx.struct_fields(t)?.into_iter().map(|f| f.1).collect();
                Some(Value::Struct(self.type_id(rt).0, self.zero_parts(&fields)?))
            }
            _ => return Err(unsupported("an erased call with a runtime result")),
        })
    }

    /// The runtime parts of [`Self::zero`]'s aggregate, each in a temporary.
    fn zero_parts(&mut self, parts: &[Ty]) -> Result<Vec<Operand>> {
        let mut ops = vec![];
        for p in parts {
            if !self.rty(p)?.is_runtime() {
                continue;
            }
            let Some(v) = self.zero(p)? else { continue };
            let x = self.temp(self.rty(p)?);
            self.emit(Stmt::Assign(Place::local(x), v));
            ops.push(Operand::Read(Place::local(x)));
        }
        Ok(ops)
    }

    /// The variants of an enum of nothing and one pointer, by their
    /// positions: the one of nothing, the other, and the pointer's type.
    fn pointer_or_nothing(&mut self, t: &Ty) -> Result<(usize, usize, RTy)> {
        let variants = self.cx.enum_variants(t)?;
        let some = variants.iter().position(|v| !v.1.is_empty());
        let none = variants.iter().position(|v| v.1.is_empty());
        let (Some(some), Some(none)) = (some, none) else {
            return Err(unsupported("a pointer of a type that is none"));
        };
        Ok((none, some, self.rty(&variants[some].1[0])?))
    }

    /// The address of the pointer that `p` holds (`core.rval.addr`): 0 where
    /// an enum of nothing and a pointer is nothing.
    fn held_address(&mut self, p: &c::Place) -> Result<Value> {
        let PlaceL::Whole(path, t) = self.place(p)? else {
            return Err(unsupported("the address of a pointer in a split place"));
        };
        let held = Operand::Read(path);
        if let Ty::Ptr { .. } = t {
            return Ok(Value::PointerAddress(held));
        }
        let (none, some, pointer) = self.pointer_or_nothing(&t)?;
        let q = self.temp(pointer);
        let out = self.temp(RTy::int(64, false));
        let zero = Operand::Integer {
            bits: 64,
            signed: false,
            value: IntegerValue::Unsigned(0),
        };
        let arms = [
            (
                some,
                vec![q],
                Value::PointerAddress(Operand::Read(Place::local(q))),
            ),
            (none, vec![], Value::Use(zero)),
        ];
        let arms = arms.map(|(variant, binds, value)| {
            let body = self.emit(Stmt::Assign(Place::local(out), value));
            self.branch_arms.insert(body.0);
            Arm {
                variant,
                binds,
                body,
            }
        });
        self.emit(Stmt::Case(held, arms.into()));
        Ok(Value::Use(Operand::Read(Place::local(out))))
    }

    /// The value of the pointer type `t` with the address `o`
    /// (`core.rval.ptr`): an enum of nothing and a pointer is nothing at 0.
    fn pointer_at(&mut self, o: Operand, t: &Ty) -> Result<Value> {
        let t = self.close(t);
        if let Ty::Ptr { .. } = t {
            return Ok(Value::AddressPointer(o));
        }
        let (none, some, held) = self.pointer_or_nothing(&t)?;
        let rt = self.rty(&t)?;
        let (p, null, out) = (self.temp(held), self.temp(RTy::bool()), self.temp(rt));
        let read = |l| Operand::Read(Place::local(l));
        self.emit(Stmt::Assign(Place::local(p), Value::AddressPointer(o)));
        self.emit(Stmt::Assign(Place::local(null), Value::IsNull(read(p))));
        let e = self.type_id(rt).0;
        self.branch(
            read(null),
            Stmt::Assign(Place::local(out), Value::Enum(e, none, vec![])),
            Stmt::Assign(Place::local(out), Value::Enum(e, some, vec![read(p)])),
        );
        Ok(Value::Use(read(out)))
    }

    fn value(&mut self, r: &c::RVal, t: &Ty) -> Result<Option<Value>> {
        Ok(match r {
            c::RVal::AnyMk {
                witnesses,
                evidence,
                o,
                ..
            } => return self.package(t, witnesses, evidence, o),
            c::RVal::Term { .. } => None,
            c::RVal::Addr { q } => {
                let l =
                    *(self.pointers.get(q)).ok_or_else(|| unsupported("the address of a place"))?;
                Some(Value::PointerAddress(Operand::Read(Place::local(l))))
            }
            c::RVal::AddrOf { p } => Some(self.held_address(p)?),
            c::RVal::Ptr { p, .. } => {
                let o = self
                    .operand(&c::Operand::Copy { p: p.clone() })?
                    .ok_or_else(|| unsupported("a pointer from no number"))?;
                Some(self.pointer_at(o, t)?)
            }
            // the type a transport changes differs only in logical
            // indices, which erasure drops: the value is the same
            c::RVal::Use { o } | c::RVal::Transport { o, .. } => self.operand(o)?.map(Value::Use),
            c::RVal::Call { f, args, .. } => match self.call(f, args)? {
                Some(v) => Some(v),
                None => self.zero(t)?,
            },
            c::RVal::CallPtr { o, args } => {
                let Some(fp) = self.operand(o)? else {
                    return Err(unsupported("a call through a logical value"));
                };
                let pt = match o {
                    c::Operand::Copy { p } | c::Operand::Move { p } => match self.place(p)? {
                        PlaceL::Whole(_, t) => t,
                        _ => return Err(unsupported("a call through a split place")),
                    },
                    _ => return Err(unsupported("a call through a constant")),
                };
                if let Ty::ExternFn { modes, params, ret } = &pt {
                    if params.len() != args.len() {
                        return Err(unsupported("a call with the wrong number of arguments"));
                    }
                    let mut out = vec![Arg::Value(fp)];
                    let mut back = vec![];
                    for ((mode, t), a) in modes.iter().zip(params).zip(args) {
                        if !self.rty(t)?.is_runtime() {
                            continue;
                        }
                        if address_behind(self.cx, *mode, t)? {
                            self.address_arg(*mode, t, a, &mut out, &mut back)?;
                        } else {
                            self.arg(*mode, t, a, &mut out)?;
                        }
                    }
                    let call = Value::Call(self.foreign_call(&pt)?, out);
                    let ret = self.rty(ret)?;
                    return Ok(Some(self.written_back(call, ret, back)));
                }
                let Ty::FnPtr { modes, params, .. } = &pt else {
                    return Err(unsupported("a call through a value not a function pointer"));
                };
                let ps: Vec<(String, (CMode, Ty))> = modes
                    .iter()
                    .zip(params)
                    .map(|(m, t)| (String::new(), (*m, t.clone())))
                    .collect();
                let args = self.args(&ps, args)?;
                Some(Value::CallPtr(fp, args))
            }
            c::RVal::Struct { ty, fields, .. } => {
                let ty = self.close(ty);
                let rt = self.rty(&ty)?;
                if !rt.is_runtime() {
                    // a Phantom value is built at no cost (`erase.phantom`)
                    return Ok(None);
                }
                let decl = self.cx.struct_fields(&ty)?;
                let mut ops = vec![];
                for (name, ft) in &decl {
                    if !self.rty(ft)?.is_runtime() {
                        continue;
                    }
                    let o = c::kernel::lookup(fields, name.as_str())
                        .ok_or_else(|| unsupported("a struct value missing a runtime field"))?;
                    ops.extend(self.operand(o)?);
                }
                Some(Value::Struct(self.type_id(rt).0, ops))
            }
            c::RVal::Variant { ty, v, fields, .. } => {
                let ty = self.close(ty);
                if !self.rty(&ty)?.is_runtime() {
                    return Ok(None);
                }
                let variants = self.cx.enum_variants(&ty)?;
                let vi = variants
                    .iter()
                    .position(|(n, _)| n == v)
                    .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
                let ops = self.operands(fields)?;
                let rt = self.rty(&ty)?;
                Some(Value::Enum(self.type_id(rt).0, vi, ops))
            }
            c::RVal::Tuple { elems, .. } => {
                let rt = self.rty(t)?;
                // a dependent tuple's logical components are in its type
                // but not among its operands
                if rt == RTy::unit() {
                    Some(Value::Use(Operand::Unit))
                } else {
                    let ops = self.operands(elems)?;
                    Some(Value::Struct(self.type_id(rt).0, ops))
                }
            }
            c::RVal::Array { elems, .. } => Some(Value::Array(self.operands(elems)?)),
            c::RVal::Repeated { o, .. } => match self.operand(o)? {
                // The operand was evaluated before this assignment.
                // Runtime repetition requires a first element to copy.
                Some(_) if matches!(&*self.rty(t)?, RTyKind::Array(_, 0)) => {
                    Some(Value::Array(vec![]))
                }
                Some(o) => Some(Value::ArrayRepeat(o)),
                None => return Err(unsupported("an array of logical values")),
            },
            c::RVal::Len { p } => {
                let PlaceL::Whole(path, source) = self.place(p)? else {
                    return Err(unsupported("the length of a place that is not whole"));
                };
                let Ty::Int { width, .. } = t else {
                    return Err(unsupported("a length that is not an integer"));
                };
                if let Ty::Array {
                    len: c::Len::Lit { n },
                    ..
                } = source
                {
                    Some(Value::Use(self.cx.usize_const(n)))
                } else {
                    Some(Value::Len(path.clone(), *width))
                }
            }
            // `core.check.replace`: `o` first, then the old cells out and
            // `o`'s in.
            c::RVal::Replace { p, o } => {
                let o = self.operand(o)?;
                match self.place(p)? {
                    PlaceL::Whole(path, _) => {
                        let rt = self.rty(t)?;
                        let old = self.temp(rt);
                        self.emit(Stmt::Assign(
                            Place::local(old),
                            Value::Use(Operand::Read(path.clone())),
                        ));
                        if let Some(o) = o {
                            self.emit(Stmt::Assign(path.clone(), Value::Use(o)));
                        }
                        Some(Value::Use(Operand::Read(Place::local(old))))
                    }
                    // A split tuple: the old components gathered, then
                    // `o`'s written into them one by one, as a write to the
                    // split place does.
                    PlaceL::Split(parts, pt) => {
                        let rt = self.rty(&pt)?;
                        // the unit value has no cells to exchange
                        if rt == RTy::unit() {
                            return Ok(Some(Value::Use(Operand::Unit)));
                        }
                        let sid = self.type_id(rt).0;
                        let ins: Vec<Place> = parts.iter().flatten().cloned().collect();
                        let old = self.temp(rt);
                        let ops = ins.iter().map(|q| Operand::Read(q.clone())).collect();
                        self.emit(Stmt::Assign(Place::local(old), Value::Struct(sid, ops)));
                        if let Some(o) = o {
                            let tmp = self.temp(rt);
                            self.emit(Stmt::Assign(Place::local(tmp), Value::Use(o)));
                            for (i, part) in ins.into_iter().enumerate() {
                                self.emit(Stmt::Assign(
                                    part,
                                    Value::Use(Operand::Read(Place::local(tmp).field(i))),
                                ));
                            }
                        }
                        Some(Value::Use(Operand::Read(Place::local(old))))
                    }
                    PlaceL::Group(parts, pt) => {
                        let old = self.read_group(&parts, &pt)?;
                        if let Some(o) = o {
                            let rt = self.rty(&pt)?;
                            let tmp = self.temp(rt);
                            self.emit(Stmt::Assign(Place::local(tmp), Value::Use(o)));
                            for (leaf, from) in group_leaves(&parts, &Place::local(tmp)) {
                                self.emit(Stmt::Assign(leaf, Value::Use(Operand::Read(from))));
                            }
                        }
                        old.map(Value::Use)
                    }
                    PlaceL::Erased(_) => None,
                    _ => return Err(unsupported("replacing a place that is not whole")),
                }
            }
        })
    }

    fn assign(&mut self, p: &c::Place, r: &c::RVal, out: &mut Vec<StmtId>) -> Result<()> {
        let start = self.stmts.len();
        let dest = self.place(p)?;
        if let PlaceL::Dyn(l, t) = &dest {
            return self.assign_dyn(*l, &t.clone(), r, start, out);
        }
        let (t, write) = match &dest {
            PlaceL::Whole(path, t) => (t.clone(), Some(path.clone())),
            PlaceL::Group(_, t) | PlaceL::Split(_, t) | PlaceL::Erased(t) => (t.clone(), None),
            PlaceL::Payload(..) | PlaceL::DynPayload(..) => {
                return Err(unsupported("writing a whole payload"));
            }
            PlaceL::Dyn(..) => unreachable!("handled above"),
        };
        let value = self.value(r, &t)?;
        self.flush(start, out);
        let Some(value) = value else {
            return Ok(());
        };
        match (dest, write) {
            (_, Some(path)) => {
                let place = path.clone();
                let id = self.emit(Stmt::Assign(place, value));
                out.push(id);
            }
            (PlaceL::Split(parts, t), None) => {
                let rt = self.rty(&t)?;
                let tmp = self.temp(rt);
                let id = self.emit(Stmt::Assign(Place::local(tmp), value));
                out.push(id);
                for (i, part) in parts.iter().flatten().enumerate() {
                    let id = self.emit(Stmt::Assign(
                        part.clone(),
                        Value::Use(Operand::Read(Place::local(tmp).field(i))),
                    ));
                    out.push(id);
                }
            }
            (PlaceL::Group(parts, t), None) => {
                let rt = self.rty(&t)?;
                let tmp = self.temp(rt);
                out.push(self.emit(Stmt::Assign(Place::local(tmp), value)));
                for (leaf, from) in group_leaves(&parts, &Place::local(tmp)) {
                    let from = Value::Use(Operand::Read(from));
                    out.push(self.emit(Stmt::Assign(leaf, from)));
                }
            }
            (_, None) => {
                // A runtime call whose result is logical: run it for its
                // effects into a place of no size.
                let tmp = self.temp(RTy::unit());
                let id = self.emit(Stmt::Assign(Place::local(tmp), value));
                out.push(id);
            }
        }
        Ok(())
    }

    /// Statements emitted since `start` that no block holds yet (temporaries
    /// of a place or a value) go into `out` in order.
    fn flush(&mut self, start: usize, out: &mut Vec<StmtId>) {
        let prologue = self.shared.as_ref().map(|s| &s.prologue_ids);
        out.extend(
            (start..self.stmts.len())
                .filter(|i| !self.branch_arms.contains(i))
                .filter(|i| prologue.is_none_or(|p| !p.contains(i)))
                .map(StmtId),
        );
    }

    // ---- statements ----

    fn bind_local(&mut self, x: &str, t: Ty) -> Result<Option<LocalId>> {
        if self.is_dyn(&t) {
            let l = self.dyn_slot(x, &t)?;
            self.names.insert(x.to_string(), Bind::Dyn(l, t));
            return Ok(None);
        }
        let rt = self.rty(&t)?;
        if !rt.is_runtime() {
            self.names.insert(x.to_string(), Bind::Erased(t));
            return Ok(None);
        }
        let l = self.new_local(x, rt);
        self.names
            .insert(x.to_string(), Bind::Place(Place::local(l), t));
        Ok(Some(l))
    }

    /// The statements of a block, the rest of each statement in turn, up to
    /// the statement that ends it.
    ///
    /// An error is located as the chapter 13 checker locates its own
    /// (`CoreError.path`): `[n]` is the `n`th statement of the chain, and a
    /// statement's nested chains are its children (see [`Error::child`]).
    fn block(&mut self, s: &c::Stmt) -> Result<StmtId> {
        let scope = self.scope.len();
        let opened = self.opened.len();
        let marks = self.opened_marks.len();
        let mut out: Vec<StmtId> = vec![];
        let mut asm = None;
        self.chain(s, &mut asm, &mut out)?;
        if let Some(b) = asm {
            self.endless_asm(b, &mut out)?;
        }
        self.scope.truncate(scope);
        self.opened.truncate(opened);
        self.opened_marks.truncate(marks);
        Ok(self.emit(Stmt::Block(out)))
    }

    /// The statements of a chain, their IR appended to `out`.
    fn chain<'s>(
        &mut self,
        mut s: &'s c::Stmt,
        asm: &mut Option<asm::Block<'s>>,
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        let mut n = 0;
        loop {
            match self.step(s, asm, out) {
                Ok(Some(rest)) => (s, n) = (rest, n + 1),
                Ok(None) => return Ok(()),
                Err(e) => {
                    let mut e = e.here();
                    e.path[0] += n;
                    return Err(e);
                }
            }
        }
    }

    /// The `i`th nested chain of a statement.
    fn nested(&mut self, i: usize, s: &c::Stmt) -> Result<StmtId> {
        self.block(s).map_err(|e| e.child(i as u32))
    }

    /// One statement of a chain, its IR appended to `out`: the rest of the
    /// chain, or `None` when the statement ends it.
    /// `asm` is the asm block that the statement is in: control leaves one
    /// only at its end, so it is the chain's, and that of the chains after
    /// its labels.
    fn step<'s>(
        &mut self,
        s: &'s c::Stmt,
        asm: &mut Option<asm::Block<'s>>,
        out: &mut Vec<StmtId>,
    ) -> Result<Option<&'s c::Stmt>> {
        {
            let start = self.stmts.len();
            let rest: &c::Stmt = match s {
                c::Stmt::Var { x, ty, rest } => {
                    let t = self.close(ty);
                    let local = self.bind_local(x, t)?;
                    self.flush(start, out);
                    // A local that also ends gets a `Start` here, at its
                    // declaration, not at its first assignment: it may be
                    // written on two branches, and its `End` may lie in a
                    // loop or a branch outside the declaration. Shared
                    // bodies keep their own handling.
                    if self.shared.is_none()
                        && self.ended.contains(x)
                        && let Some(l) = local
                    {
                        out.push(self.emit(Stmt::Start(l)));
                    }
                    rest
                }
                // `abort(&a)` ends the run: nothing after it runs, and its
                // result, of type `!`, is never written
                c::Stmt::Assign {
                    r: c::RVal::Call { f, .. },
                    ..
                } if self.aborts(f) => {
                    out.push(self.emit(Stmt::Abort));
                    return Ok(None);
                }
                // an instruction of an asm block (`asm.instr`)
                c::Stmt::Assign {
                    r: c::RVal::Call { f, args, .. },
                    rest,
                    ..
                } if let (Some(b), Some(sig)) = (asm.as_mut(), self.instruction(f)) => {
                    self.asm_line(b, &sig, args, None)?;
                    rest
                }
                c::Stmt::Assign { p, r, rest } => {
                    self.assign(p, r, out)?;
                    rest
                }
                // Opening a logical value introduces no runtime tables.
                // Keep the computation in its continuation.
                c::Stmt::OpenAny { ty, body, .. } if ty.is_logical() => body,
                c::Stmt::OpenAny { p, types, body, .. } => {
                    self.open_package(p, types)?;
                    self.flush(start, out);
                    body
                }
                // a step: nothing at run time
                c::Stmt::LetE { rest, .. }
                | c::Stmt::Unpack { rest, .. }
                | c::Stmt::Destruct { rest, .. }
                | c::Stmt::Pack { rest, .. }
                | c::Stmt::Select { rest, .. }
                // `clear p` (RFC 0032) ends a plain value: no run-time effect.
                | c::Stmt::Clear { rest, .. }
                | c::Stmt::Bind { rest, .. } => rest,
                c::Stmt::Address { q, p, rest, .. } => {
                    if asm::uses_address(q, rest) {
                        if asm.is_some() {
                            return Err(unsupported("an address taken in asm code"));
                        }
                        self.name_pointer(q, p)?;
                        self.flush(start, out);
                    }
                    rest
                }
                c::Stmt::Release { x, rest, .. } => {
                    self.names.remove(x);
                    rest
                }
                c::Stmt::EndE { x, rest } => {
                    if let Some(Bind::Place(path, _)) = self.names.get(x)
                        && let Some(l) = path.as_local()
                    {
                        match asm {
                            Some(b) => b.end(l),
                            None => out.push(self.emit(Stmt::End(l))),
                        }
                    }
                    rest
                }
                c::Stmt::Hold { x, p, rest, .. } => {
                    self.hold(x, p)?;
                    self.flush(start, out);
                    rest
                }
                c::Stmt::HoldCall {
                    x, f, args, rest, ..
                } => {
                    self.hold_call(x, f, args, out)?;
                    rest
                }
                c::Stmt::Enter { v, f, x, args, rest, .. } => {
                    let Some(sig) = self.enter_sig(f)? else {
                        return Err(unsupported("an erased entry"));
                    };
                    let FnResult::Owned {ty} = sig.ret else {
                        return Err(unsupported("enter requires a runtime result"));
                    };
                    self.bind_local(v, ty)?;
                    let p = c::Place::Loc { x: x.clone() };
                    let arg = if matches!(sig.params.first(), Some((_, (CMode::Mut, _)))) { CArg::Mut {p} } else { CArg::Shr {p} };
                    let r = c::RVal::Call {
                        f: f.clone(),
                        args: std::iter::once(arg).chain(args.iter().cloned()).collect(),
                        largs: vec![],
                        binds: vec![],
                        apart: vec![],
                    };
                    self.assign(&c::Place::Loc { x: v.clone() }, &r, out)?;
                    rest
                }
                // A checked empty case has no returning path. In particular,
                // never has no tag to read or runtime payload to move.
                c::Stmt::Case { arms, .. } if arms.is_empty() => {
                    out.push(self.emit(Stmt::Abort));
                    return Ok(None);
                }
                c::Stmt::CasePlace { arms, .. } if arms.is_empty() => {
                    out.push(self.emit(Stmt::Abort));
                    return Ok(None);
                }
                c::Stmt::Case { o, arms, .. } => {
                    let id = self.case(o, arms, start, out)?;
                    out.push(id);
                    return Ok(None);
                }
                c::Stmt::Asm {
                    arch,
                    inputs,
                    new,
                    rest,
                } => {
                    *asm = Some(self.start_asm(arch, inputs, new, rest, out));
                    rest
                }
                c::Stmt::EndAsm { gone, rest } => {
                    let Some(b) = asm.take() else {
                        return Err(unsupported("the end of asm code outside it"));
                    };
                    self.end_asm(b, gone, out)?;
                    rest
                }
                c::Stmt::Labels { points, rest } => {
                    self.asm_labels(points, rest, asm, out)?;
                    return Ok(None);
                }
                c::Stmt::Branch { r, taken, rest, .. } => {
                    self.asm_jump(asm, r, taken)?;
                    rest
                }
                c::Stmt::Goto { r, taken } => {
                    self.asm_jump(asm, r, taken)?;
                    if let Some(b) = asm {
                        b.end_piece(asm::Exit::Never);
                    }
                    return Ok(None);
                }
                // in asm code, the text goes on into the label
                c::Stmt::Jump { j, .. } if let Some(b) = asm => {
                    b.end_piece(asm::Exit::Falls(j));
                    return Ok(None);
                }
                c::Stmt::Absurd { .. } if let Some(b) = asm => {
                    b.end_piece(asm::Exit::Never);
                    return Ok(None);
                }
                c::Stmt::SelectVal { o, v, binds, rest, .. } => {
                    self.select_val(o, v, binds, out)?;
                    rest
                }
                c::Stmt::CasePlace { p, arms, .. } => {
                    let id = self.case_place(p, arms, start, out)?;
                    out.push(id);
                    return Ok(None);
                }
                c::Stmt::Join { j, body, rest, .. } => {
                    // `j` names this join in `rest` alone. In `body`, and
                    // after the statement, it names an outer one again.
                    let label = self.new_label();
                    let saved = self.names.clone();
                    let after = self.nested(0, body)?;
                    self.names = saved;
                    let outer = self.bind_label(j, label);
                    let first = self.nested(1, rest)?;
                    self.restore_label(j, outer);
                    let looped = self.emit(Stmt::Loop(label, first));
                    out.push(looped);
                    out.push(after);
                    return Ok(None);
                }
                c::Stmt::Loop { l, body, rest, .. } => {
                    let label = self.new_label();
                    let saved = self.names.clone();
                    let outer = self.bind_label(l, label);
                    let inner = self.nested(0, body)?;
                    self.restore_label(l, outer);
                    self.names = saved;
                    let looped = self.emit(Stmt::Loop(label, inner));
                    out.push(looped);
                    let after = self.nested(1, rest)?;
                    out.push(after);
                    return Ok(None);
                }
                c::Stmt::Jump { j: l, .. } | c::Stmt::Break { l, .. } => {
                    let (label, depth) = self.find_label(l)?;
                    self.release_opened_slots(depth);
                    self.flush(start, out);
                    let id = self.emit(Stmt::Break(label));
                    out.push(id);
                    return Ok(None);
                }
                c::Stmt::Continue { l, .. } => {
                    let (label, depth) = self.find_label(l)?;
                    self.release_opened_slots(depth);
                    self.flush(start, out);
                    let id = self.emit(Stmt::Continue(label));
                    out.push(id);
                    return Ok(None);
                }
                c::Stmt::Ret { o, .. } if self.shared.is_some() => {
                    self.ret_shared(o, start, out)?;
                    return Ok(None);
                }
                c::Stmt::Ret { o, .. } => {
                    let o = self.operand(o)?.unwrap_or(Operand::Unit);
                    self.release_opened_slots(0);
                    self.flush(start, out);
                    let id = self.emit(Stmt::Return(o));
                    out.push(id);
                    return Ok(None);
                }
                c::Stmt::RetPlaces { ps, .. } => {
                    self.return_places(ps, out)?;
                    return Ok(None);
                }
                // An absurd statement is unreachable (its proof of `False`).
                c::Stmt::Absurd { .. } => {
                    let id = self.emit(Stmt::Unreachable);
                    out.push(id);
                    return Ok(None);
                }
            };
            Ok(Some(rest))
        }
    }

    fn new_label(&mut self) -> usize {
        let id = self.next_label;
        self.next_label += 1;
        id
    }

    /// Makes `name` mean `id`, and returns what it meant before.
    fn bind_label(&mut self, name: &str, id: usize) -> Option<(usize, usize)> {
        self.labels
            .insert(name.to_string(), (id, self.opened_marks.len()))
    }

    fn restore_label(&mut self, name: &str, outer: Option<(usize, usize)>) {
        match outer {
            Some(outer) => self.labels.insert(name.to_string(), outer),
            None => self.labels.remove(name),
        };
    }

    fn find_label(&self, name: &str) -> Result<(usize, usize)> {
        self.labels
            .get(name)
            .copied()
            .ok_or_else(|| unsupported("a jump to a label not in scope"))
    }

    /// `hold x = M p`: `x` names `p`, with each index fixed at the hold.
    fn hold(&mut self, x: &str, p: &c::Place) -> Result<()> {
        let bind = match self.place(p)? {
            PlaceL::Whole(path, t) => {
                let mut fixed = vec![];
                for step in path.path {
                    fixed.push(match step {
                        Proj::Element(ix) => {
                            let word = self.cx.usize_rty();
                            Proj::Element(self.fixed(ix, word))
                        }
                        other => other,
                    });
                }
                let path = Place {
                    root: path.root,
                    path: fixed,
                };
                Bind::Place(path, t)
            }
            PlaceL::Group(bs, t) => Bind::Group(bs, t),
            PlaceL::Split(parts, t) => Bind::Split(parts, t),
            PlaceL::Erased(t) => Bind::Erased(t),
            PlaceL::Payload(..) | PlaceL::DynPayload(..) => {
                return Err(unsupported("holding a whole payload"));
            }
            PlaceL::Dyn(l, t) => Bind::Dyn(l, t),
        };
        self.names.insert(x.to_string(), bind);
        Ok(())
    }

    /// `hold x = f(..)`: the accessor returns a descriptor for a slice and a pointer for other places.
    fn hold_call(
        &mut self,
        x: &str,
        f: &c::Target,
        args: &[CArg],
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        if self.hold_erased(x, f)? || self.hold_shared(x, f, args, out)? {
            return Ok(());
        }
        let start = self.stmts.len();
        let Some(f) = self.resolve(f)? else {
            return Err(unsupported(
                "a call of a function the program does not declare",
            ));
        };
        if let Some(c::Intrinsic::Mem {
            op: c::MemOp::SharedStatic { x: name },
        }) = f.sig.intrinsic
            && let FnResult::Places { components } = &f.sig.ret
            && let [(_, of)] = components.as_slice()
        {
            // the place of a shared static, known here (`static.shared`)
            let bind = match self.cx.static_ids.contains_key(name.as_str()) {
                true => Bind::Place(self.data_place(Data::Static(name.to_string())), of.clone()),
                false => Bind::Erased(of.clone()),
            };
            self.names.insert(x.to_string(), bind);
            return Ok(());
        }
        if matches!(
            f.sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::CoerceRef | c::MemOp::CoerceMut
            })
        ) {
            self.hold_coerce(x, &f.types, args)?;
            self.flush(start, out);
            return Ok(());
        }
        if matches!(
            f.sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::View | c::MemOp::ViewMut
            })
        ) {
            self.hold_view(x, &f.types, args)?;
            self.flush(start, out);
            return Ok(());
        }
        if self.cx.shares(&f.g, &f.sig, &f.types, &f.evs) {
            let sig = shared_sig(self.cx, Some(f.sig))?;
            return self.hold_shared_fn(x, (&f.g, &sig), &f.types, &f.evs, args, out);
        }
        let sig = self.signature_at(&f)?;
        let Called {
            g,
            types,
            evs,
            sig: declared,
        } = f;
        let FnResult::Places { components } = &sig.ret else {
            return Err(unsupported("a hold of a call that yields no place"));
        };
        let (args, back) = self.call_args(&declared, &sig, args)?;
        if !back.is_empty() {
            return Err(unsupported("a borrow from a copy of a tuple"));
        }
        let rt = result_rty(self.cx, &sig.ret)?;
        let tmp = self.temp(rt);
        // `via`, `via_mut` (RFC 0107 `ptr.borrow`): the place is at the pointer.
        // `static_get`: it is at the address, or the address and length of a
        // slice.
        let v = if matches!(
            sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::Via | c::MemOp::ViaMut | c::MemOp::StaticGet
            })
        ) {
            match args.first() {
                Some(Arg::Value(p)) => Value::Use(p.clone()),
                Some(Arg::Moved(p)) => Value::Use(Operand::Read(p.clone())),
                _ => return Err(unsupported("via without its pointer")),
            }
        } else if matches!(
            sig.intrinsic,
            Some(c::Intrinsic::Mem {
                op: c::MemOp::CellGet | c::MemOp::CellGetMut
            })
        ) {
            // the content of a cell: a place with bytes is passed
            match args.first() {
                Some(Arg::Shared(p)) => Value::Address(p.clone().field(0)),
                _ => Value::Use(Operand::Unit),
            }
        } else {
            Value::Call(self.callee(&g, types, evs)?, args)
        };
        self.emit(Stmt::Assign(Place::local(tmp), v));
        self.flush(start, out);
        let bind = match components.as_slice() {
            [(_, t)] if !self.rty(t)?.is_runtime() => Bind::Erased(t.clone()),
            [(_, t)] if self.cx.descriptor(t)? => Bind::Place(Place::local(tmp), t.clone()),
            [(_, t)] => Bind::Place(Place::local(tmp).then(Proj::Deref), t.clone()),
            _ => {
                let mut parts = vec![];
                let mut i = 0;
                for (_, t) in components {
                    if self.rty(t)?.is_runtime() {
                        let field = Place::local(tmp).field(i);
                        parts.push(Some(if self.cx.descriptor(t)? {
                            field
                        } else {
                            field.deref()
                        }));
                        i += 1;
                    } else {
                        parts.push(None);
                    }
                }
                Bind::Split(
                    parts,
                    Ty::tuple(components.iter().map(|c| c.1.clone()).collect()),
                )
            }
        };
        self.names.insert(x.to_string(), bind);
        Ok(())
    }

    /// The value an accessor returns for its yielded places, each a pointer
    /// or a descriptor ([`result_rty`]). A place of a type with no runtime
    /// value has none.
    fn yield_pointers(&mut self, ptrs: &[LocalId]) -> Operand {
        let read = |p: &LocalId| Operand::Read(Place::local(*p));
        match ptrs {
            [] => Operand::Unit,
            [one] => read(one),
            _ => {
                let types = ptrs
                    .iter()
                    .map(|p| self.types[self.locals[p.0].ty.0])
                    .collect();
                let rt = RTy::tuple(types);
                let sid = self.type_id(rt).0;
                let tmp = self.temp(rt);
                let ops = ptrs.iter().map(read).collect();
                self.emit(Stmt::Assign(Place::local(tmp), Value::Struct(sid, ops)));
                read(&tmp)
            }
        }
    }

    fn return_places(&mut self, ps: &[c::Place], out: &mut Vec<StmtId>) -> Result<()> {
        let start = self.stmts.len();
        let mut addrs = vec![];
        for p in ps {
            match self.place(p)? {
                PlaceL::Whole(path, t) => {
                    let rt = self.rty(&t)?;
                    if !rt.is_runtime() {
                        continue;
                    }
                    let (ty, value) = if self.cx.descriptor(&t)? {
                        (rt, Value::Use(Operand::Read(path)))
                    } else {
                        (RTy::ptr(rt), Value::Address(path))
                    };
                    let tmp = self.temp(ty);
                    self.emit(Stmt::Assign(Place::local(tmp), value));
                    addrs.push(tmp);
                }
                PlaceL::Erased(_) => {}
                // A dynamic place in a shared body: its address, as bytes.
                PlaceL::Dyn(l, _) => addrs.push(l),
                _ => return Err(unsupported("yielding a split place or a payload")),
            }
        }
        let o = self.yield_pointers(&addrs);
        // Yielded places are rooted in the arguments, never in the slots
        // a shared body makes on entry.
        self.release_slots();
        self.flush(start, out);
        let id = self.emit(Stmt::Return(o));
        out.push(id);
        Ok(())
    }

    /// `select o as V(x..)` by value: a union stores no tag, so each runtime
    /// component of its `V` payload moves into its local.
    fn select_val(
        &mut self,
        o: &c::Operand,
        v: &str,
        binds: &[String],
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        let p = match o {
            c::Operand::Copy { p } | c::Operand::Move { p } => p,
            _ => return Err(unsupported("a select of a constant")),
        };
        // a dynamic place, in a shared body, gives each field by its address
        let (PlaceL::Whole(_, t) | PlaceL::Dyn(_, t)) = self.place(p)? else {
            return Err(unsupported("a select of a place that is not whole"));
        };
        let variants = self.cx.enum_variants(&t)?;
        let (_, us) = variants
            .iter()
            .find(|e| e.0 == v)
            .ok_or_else(|| unsupported("a variant its union does not declare"))?;
        let runtime = us.iter().enumerate().filter(|e| !e.1.is_logical());
        for (x, (i, u)) in binds.iter().zip(runtime) {
            self.bind_local(x, u.clone())?;
            let field = c::Place::Field {
                p: Box::new(c::Place::Payload {
                    p: Box::new(p.clone()),
                    variant: v.to_string(),
                }),
                f: i.to_string(),
            };
            let r = c::RVal::Use {
                o: c::Operand::Move { p: field },
            };
            self.assign(&c::Place::Loc { x: x.clone() }, &r, out)?;
        }
        Ok(())
    }

    fn case(
        &mut self,
        o: &c::Operand,
        arms: &[(String, c::CaseArm)],
        start: usize,
        out: &mut Vec<StmtId>,
    ) -> Result<StmtId> {
        let t = match o {
            c::Operand::Copy { p } | c::Operand::Move { p } => match self.place(p)? {
                PlaceL::Whole(_, t)
                | PlaceL::Erased(t)
                | PlaceL::Group(_, t)
                | PlaceL::Split(_, t) => t,
                PlaceL::Payload(..) | PlaceL::DynPayload(..) => {
                    return Err(unsupported("a case on a whole payload"));
                }
                PlaceL::Dyn(l, t) => return self.case_dyn(l, &t, arms, start, out),
            },
            c::Operand::Const {
                c: Const::Bool { .. },
            } => Ty::Bool,
            _ => return Err(unsupported("a case on a constant")),
        };
        let scrutinee = self
            .operand(o)?
            .ok_or_else(|| unsupported("a case on a logical value"))?;
        self.flush(start, out);
        if t == Ty::Bool {
            let arm = |name: &str| {
                arms.iter()
                    .position(|a| a.0 == name)
                    .map(|i| (i, &arms[i].1.1))
                    .ok_or_else(|| unsupported("a case on bool without both arms"))
            };
            let saved = self.names.clone();
            let (i, yes) = arm("true")?;
            let yes = self.nested(i, yes)?;
            self.names = saved.clone();
            let (i, no) = arm("false")?;
            let no = self.nested(i, no)?;
            self.names = saved;
            return Ok(self.emit(Stmt::If(scrutinee, yes, no)));
        }
        let variants = self.cx.enum_variants(&t)?;
        let mut out_arms = vec![];
        let saved = self.names.clone();
        for (i, (v, (binds, body))) in arms.iter().enumerate() {
            let vi = variants
                .iter()
                .position(|(n, _)| n == v)
                .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
            let mut locals = vec![];
            // Core permits a whole payload to be ignored. A runtime value
            // case still consumes each represented field, even without a
            // source name. Keep the destinations out of the name map.
            let payload = variants[vi].1.iter().filter(|ft| !ft.is_logical());
            if let Some(names) = binds {
                for (x, ft) in names.iter().zip(payload) {
                    locals.extend(self.bind_local(x, ft.clone())?);
                }
            } else {
                for ft in payload {
                    let rt = self.rty(ft)?;
                    if rt.is_runtime() {
                        locals.push(self.temp(rt));
                    }
                }
            }
            let body = self.nested(i, body)?;
            self.names = saved.clone();
            out_arms.push(Arm {
                variant: vi,
                binds: locals,
                body,
            });
        }
        Ok(self.emit(Stmt::Case(scrutinee, out_arms)))
    }

    fn case_place(
        &mut self,
        p: &c::Place,
        arms: &[(String, c::Stmt)],
        start: usize,
        out: &mut Vec<StmtId>,
    ) -> Result<StmtId> {
        let (path, t) = match self.place(p)? {
            PlaceL::Whole(path, t) => (path, t),
            PlaceL::Dyn(l, t) => return self.case_place_dyn(l, &t, arms, start, out),
            _ => return Err(unsupported("a case on a place that is not whole")),
        };
        let place = path.clone();
        self.flush(start, out);
        let saved = self.names.clone();
        if t == Ty::Bool {
            let arm = |name: &str| {
                arms.iter()
                    .position(|a| a.0 == name)
                    .map(|i| (i, &arms[i].1))
                    .ok_or_else(|| unsupported("a case on bool without both arms"))
            };
            let (i, yes) = arm("true")?;
            let yes = self.nested(i, yes)?;
            self.names = saved.clone();
            let (i, no) = arm("false")?;
            let no = self.nested(i, no)?;
            self.names = saved;
            return Ok(self.emit(Stmt::If(Operand::Read(place), yes, no)));
        }
        let variants = self.cx.enum_variants(&t)?;
        let mut out_arms = vec![];
        for (i, (v, body)) in arms.iter().enumerate() {
            let vi = variants
                .iter()
                .position(|(n, _)| n == v)
                .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
            let body = self.nested(i, body)?;
            self.names = saved.clone();
            out_arms.push(Arm {
                variant: vi,
                binds: vec![],
                body,
            });
        }
        Ok(self.emit(Stmt::CasePlace(place, out_arms)))
    }
}

fn named(t: &Ty) -> &str {
    match t {
        Ty::Named { name, .. } => name,
        _ => "",
    }
}

/// A signature at closed type arguments.
/// The function a member call of `trait` at the concrete `args` (receiver
/// first) runs, and its type arguments, given the call's own `types`
/// (`core.check.trait`). The implementation's function takes the
/// implementation's parameters, as they are at the receiver and arguments,
/// first; a member the implementation names no function for is the trait's
/// default, which takes the receiver and the trait's arguments first.
pub(crate) fn member_fn(
    cx: &Cx<'_>,
    r#trait: &str,
    args: &[Ty],
    m: &str,
    types: c::List<Ty>,
    evs: c::List<c::Ev>,
) -> Result<Resolved3> {
    if args.is_empty() {
        return Err(unsupported("a member call with no receiver"));
    }
    // the implementation the receiver's evidence names: nothing is
    // selected (`core.check.evidence`)
    let e = evs
        .first()
        .ok_or_else(|| unsupported("a member call without its receiver's evidence"))?;
    let c::Ev::Impl {
        name,
        types: ps,
        reqs,
        ..
    } = e
    else {
        return Err(unsupported(
            "a member call whose receiver's evidence names no implementation",
        ));
    };
    let i = cx.impl_named(name).ok_or_else(|| {
        unsupported("a member call of an implementation the program does not declare")
    })?;
    let decl = trait_decl(cx, r#trait)?;
    if let Some(g) = c::kernel::lookup(&i.members, m) {
        // evidence names its types as substitution leaves them
        let all: c::List<Ty> = ps
            .iter()
            .map(|t| cx.norm(t, &[], &[]))
            .chain(types)
            .collect();
        let own = c::kernel::lookup(&decl.members, m)
            .map_or(&[][..], |sig| c::member_evidence(&evs, &sig.type_params));
        let evs = reqs.iter().chain(own).cloned().collect();
        return Ok(((*g), all, evs));
    }
    let g = c::kernel::lookup(&decl.defaults, m)
        .ok_or_else(|| unsupported("a member its implementation does not name"))?;
    let all = args.iter().cloned().chain(types).collect();
    Ok(((*g), all, evs))
}

/// A normalized type of permissions with none in it (`Kernel.isPartless`).
fn partless(t: &Ty) -> bool {
    matches!(t, Ty::Tuple { elems, .. } if elems.iter().all(partless))
}

/// A borrowed value of the type `t`, which has no permissions in it.
fn nothing(t: &Ty) -> Bind {
    match t {
        Ty::Tuple { elems, .. } if !elems.is_empty() => {
            Bind::Group(elems.iter().map(nothing).collect(), t.clone())
        }
        _ => Bind::Split(vec![], t.clone()),
    }
}

/// The type whose values a `drop` of this closed signature ends.
fn self_ty(sig: &RuntimeSig) -> Result<Ty> {
    match sig.params.first() {
        Some((_, (_, t))) => Ok(t.clone()),
        None => Err(unsupported("a drop without a value")),
    }
}

/// The result of a `drop` that borrows no permission and gives none, so that
/// a value goes without a call in the source (`values.drop.discard`); `None`
/// for any other `drop`. The signature is closed.
fn drops_freely(sig: &RuntimeSig) -> Option<&Ty> {
    let c::FnResult::Owned { ty } = &sig.ret else {
        return None;
    };
    let nothing = partless(ty) && sig.params.iter().skip(1).all(|q| partless(&q.1.1));
    nothing.then_some(ty)
}

/// What a call runs: the function, its type arguments, the evidence for
/// its bounds there, and its signature at them.
pub(crate) type Resolved = (String, c::List<Ty>, c::List<c::Ev>, RuntimeSig);
/// [`Resolved`] with the signature as it is declared.
struct Called<'p> {
    g: c::Name,
    types: c::List<Ty>,
    evs: c::List<c::Ev>,
    sig: std::borrow::Cow<'p, c::FnSig>,
}
/// [`Resolved`] without the signature.
pub(crate) type Resolved3 = (c::Name, c::List<Ty>, c::List<c::Ev>);

/// What translation needs of a signature at closed types: no contract, and
/// no type parameters.
pub(crate) struct RuntimeSig {
    pub params: Vec<(String, (CMode, Ty))>,
    pub ret: FnResult,
    pub intrinsic: Option<c::Intrinsic>,
}

/// What the shared body of a function needs of its signature, whose types
/// may name its type parameters.
pub(crate) struct SharedSig {
    pub type_params: Vec<c::TyParam>,
    /// The enums among the types of the parameters and the result whose layout
    /// depends on a type parameter. The caller passes what it knows of each.
    pub enums: Vec<Ty>,
    pub params: Vec<(String, (CMode, Ty))>,
    pub ret: FnResult,
    pub intrinsic: Option<c::Intrinsic>,
    /// The signature's `needs`, whose pointers a body names.
    pub needs: Vec<c::NeedsParam>,
}

impl RuntimeSig {
    /// These parameters and this result with every type as `close` gives it.
    fn closed(
        params: &[(String, (CMode, Ty))],
        ret: &FnResult,
        intrinsic: Option<c::Intrinsic>,
        close: impl Fn(&Ty) -> Ty,
    ) -> RuntimeSig {
        let ret = match ret {
            FnResult::Owned { ty } => FnResult::Owned { ty: close(ty) },
            FnResult::Places { components } => FnResult::Places {
                components: components.iter().map(|(m, t)| (*m, close(t))).collect(),
            },
        };
        let params = params.iter();
        let params = params.map(|(x, (mode, t))| (x.clone(), (*mode, close(t))));
        RuntimeSig {
            params: params.collect(),
            ret,
            intrinsic,
        }
    }
}

impl SharedSig {
    /// With the type parameters replaced as `s` says, each carrying the
    /// evidence `evs` gives its bounds, under the type parameters `scope`.
    pub(crate) fn at(
        &self,
        cx: &Cx<'_>,
        s: &Subst,
        evs: &EvSubst,
        scope: &[c::TyParam],
    ) -> RuntimeSig {
        RuntimeSig::closed(&self.params, &self.ret, self.intrinsic, |t| {
            cx.close_ev(t, s, evs, &self.type_params, scope)
        })
    }
}

pub(crate) fn close_sig(cx: &Cx<'_>, sig: &c::FnSig, s: &Subst, evs: &EvSubst) -> RuntimeSig {
    close_sig_ev(cx, sig, s, evs, &[])
}

/// [`close_sig`] under the type parameters `scope` ([`Cx::close_in`]).
pub(crate) fn close_sig_in(
    cx: &Cx<'_>,
    sig: &c::FnSig,
    s: &Subst,
    scope: &[c::TyParam],
) -> RuntimeSig {
    close_sig_ev(cx, sig, s, &EvSubst::new(), scope)
}

/// A signature's types with its type parameters replaced as `s` says,
/// each carrying the evidence `evs` gives its bounds ([`Cx::close_ev`]),
/// under the type parameters `scope`.
pub(crate) fn close_sig_ev(
    cx: &Cx<'_>,
    sig: &c::FnSig,
    s: &Subst,
    evs: &EvSubst,
    scope: &[c::TyParam],
) -> RuntimeSig {
    close_sig_ev_over(cx, sig, &sig.type_params, s, evs, scope)
}

/// [`close_sig_ev`] where `s` replaces the type parameters `params`, not
/// the signature's own: a trait member's, written over its trait's.
pub(crate) fn close_sig_ev_over(
    cx: &Cx<'_>,
    sig: &c::FnSig,
    params: &[c::TyParam],
    s: &Subst,
    evs: &EvSubst,
    scope: &[c::TyParam],
) -> RuntimeSig {
    RuntimeSig::closed(&sig.params, &sig.ret, sig.intrinsic, |t| {
        cx.close_ev(t, s, evs, params, scope)
    })
}

/// The runtime result of a function: its value, or a pointer per yielded
/// place, or the place's descriptor if it has one (`Cx::descriptor`).
pub(crate) fn result_rty(cx: &Cx<'_>, r: &FnResult) -> Result<RTy> {
    Ok(match r {
        FnResult::Owned { ty } => {
            let rt = cx.rty(ty)?;
            if rt.is_runtime() { rt } else { RTy::unit() }
        }
        FnResult::Places { components } => {
            let mut ptrs = vec![];
            for (_, t) in components {
                let rt = cx.rty(t)?;
                if rt.is_runtime() {
                    ptrs.push(if cx.descriptor(t)? { rt } else { RTy::ptr(rt) });
                }
            }
            match ptrs.len() {
                1 => ptrs.pop().unwrap(),
                _ => RTy::tuple(ptrs),
            }
        }
    })
}

impl<'a, 'p> Fx<'a, 'p> {
    // Track even calls with no relocation (erased targets and intrinsics).
    // The instance's own declaration is checked separately by name.
    /// A declared signature, or the built-in tuple scope's.
    fn read_sig(&mut self, name: &str) -> Option<std::borrow::Cow<'p, c::FnSig>> {
        let i = self.cx.fn_id(name);
        if self.cx.track_reads && self.reads.last() != Some(&i) {
            self.reads.push(i);
        }
        match i {
            Some(i) => self.cx.runtime_signature(i).map(std::borrow::Cow::Borrowed),
            None => (self.cx)
                .built_in_signature(name)
                .map(std::borrow::Cow::Owned),
        }
    }

    fn new(cx: &'a Cx<'p>, s: Subst) -> Self {
        Fx {
            cx,
            reads: vec![],
            s,
            locals: vec![],
            stmts: vec![],
            branch_arms: Default::default(),
            types: vec![],
            type_ids: FxMap::default(),
            callees: vec![],
            callee_ids: FxMap::default(),
            names: FxMap::default(),
            labels: FxMap::default(),
            opened_marks: vec![],
            next_label: 0,
            shared: None,
            ended: Default::default(),
            opened: vec![],
            pointers: FxMap::default(),
            scope: vec![],
            params: vec![],
            evs: EvSubst::new(),
            tables: vec![],
            members: vec![],
            defaults: vec![],
            data: vec![],
        }
    }

    fn group_param(
        &mut self,
        x: &str,
        mode: CMode,
        t: &Ty,
        params: &mut Vec<Param>,
    ) -> Result<Bind> {
        let rt = self.rty(t)?;
        if !rt.is_runtime() {
            return Ok(Bind::Erased(t.clone()));
        }
        if let Ty::Tuple { elems, .. } = t
            && !elems.is_empty()
        {
            let mut parts = vec![];
            for (i, et) in elems.iter().enumerate() {
                parts.push(self.group_param(&format!("{x}.{i}"), mode, et, params)?);
            }
            return Ok(Bind::Group(parts, t.clone()));
        }
        let local = self.new_local(x, rt);
        params.push(Param {
            local,
            mode: super::link::mode(mode),
            limits: None,
            apart: true,
        });
        Ok(Bind::Place(Place::local(local), t.clone()))
    }

    /// The IR parameters of core parameter `x` of a concrete type, `x` bound
    /// to them: none for a logical one, one per runtime component for a
    /// lent tuple.
    fn param(&mut self, x: &str, mode: CMode, t: &Ty, params: &mut Vec<Param>) -> Result<()> {
        let rt = self.rty(t)?;
        if !rt.is_runtime() {
            self.names.insert(x.to_string(), Bind::Erased(t.clone()));
            return Ok(());
        }
        let ir_mode = super::link::mode(mode);
        match (mode, t) {
            (CMode::Shr | CMode::Mut, Ty::Tuple { elems, .. })
                if elems
                    .iter()
                    .any(|e| matches!(e,Ty::Tuple{elems,..} if !elems.is_empty())) =>
            {
                let b = self.group_param(x, mode, t, params)?;
                self.names.insert(x.to_string(), b);
            }
            (CMode::Shr | CMode::Mut, Ty::Tuple { elems, .. }) => {
                let mut parts = vec![];
                for (i, et) in elems.iter().enumerate() {
                    let ert = self.rty(et)?;
                    if ert.is_runtime() {
                        let local = self.new_local(&format!("{x}.{i}"), ert);
                        params.push(Param {
                            local,
                            mode: ir_mode,
                            limits: None,
                            apart: true,
                        });
                        parts.push(Some(Place::local(local)));
                    } else {
                        parts.push(None);
                    }
                }
                self.names
                    .insert(x.to_string(), Bind::Split(parts, t.clone()));
            }
            _ => {
                let local = self.new_local(x, rt);
                params.push(Param {
                    local,
                    mode: ir_mode,
                    limits: None,
                    apart: true,
                });
                self.names
                    .insert(x.to_string(), Bind::Place(Place::local(local), t.clone()));
            }
        }
        Ok(())
    }

    /// A parameter that foreign code passes as one address ([`one_address`]).
    fn address_param(
        &mut self,
        x: &str,
        mode: CMode,
        t: &Ty,
        params: &mut Vec<Param>,
    ) -> Result<()> {
        let rt = self.rty(t)?;
        let runs = rt.is_runtime();
        let local = self.new_local(x, if runs { rt } else { RTy::unit() });
        params.push(Param {
            local,
            mode: super::link::mode(mode),
            limits: None,
            apart: true,
        });
        let bind = match runs {
            true => Bind::Place(Place::local(local), t.clone()),
            false => Bind::Erased(t.clone()),
        };
        self.names.insert(x.to_string(), bind);
        Ok(())
    }

    /// The parameters of a function of the signature `closed`, which is
    /// `declared` at the type arguments here.
    fn param_of(
        &mut self,
        declared: &c::FnSig,
        closed: &RuntimeSig,
        i: usize,
        params: &mut Vec<Param>,
    ) -> Result<()> {
        let (x, (mode, t)) = &closed.params[i];
        if declared.c_abi && one_address(*mode, &declared.params[i].1.1) {
            return self.address_param(x, *mode, t, params);
        }
        self.param(x, *mode, t, params)
    }

    /// The lowered function. A live session keeps it.
    fn finish(
        mut self,
        name: String,
        linkage: crate::Linkage,
        params: Vec<Param>,
        result: TypeId,
        body: Option<StmtId>,
    ) -> Lowered {
        self.stmts.shrink_to_fit();
        self.locals.shrink_to_fit();
        self.callees.shrink_to_fit();
        self.tables.shrink_to_fit();
        Lowered {
            reads: self.reads,
            function: Function {
                name,
                linkage,
                params,
                result,
                locals: self.locals,
                body,
                statements: self.stmts,
            },
            slots: LocalSlots {
                generated_symbol: None,
                imported: None,
                rust: None,
                types: self.types,
                callees: self.callees,
                tables: self.tables,
                receivers: vec![],
                members: self.members,
                defaults: self.defaults,
                data: self.data,
            },
        }
    }
}

/// The name of a function at type arguments.
pub(crate) fn instance_name(inst: &Instance) -> String {
    let (types, chosen) = inst.key.displayed_arguments();
    if types.is_empty() {
        inst.name.to_string()
    } else {
        let shown = std::fmt::from_fn(|f| super::ty::arguments(f, types, chosen));
        format!("{}<{shown}>", inst.name)
    }
}

/// The names the statements of a body end with `end`, in every nested
/// chain: the `end` of a local may lie inside a loop or a branch outside
/// its declaration. A `var` of one of these names gets a `Start`.
fn ended_names(s: &c::Stmt, out: &mut std::collections::HashSet<String>) {
    let mut s = s;
    loop {
        match s {
            c::Stmt::EndE { x, rest } => {
                out.insert(x.clone());
                s = rest;
            }
            c::Stmt::Case { arms, .. } => {
                for (_, arm) in arms {
                    ended_names(&arm.1, out);
                }
                return;
            }
            c::Stmt::CasePlace { arms, .. } => {
                for (_, arm) in arms {
                    ended_names(arm, out);
                }
                return;
            }
            c::Stmt::Join { body, rest, .. } => {
                ended_names(body, out);
                s = rest;
            }
            c::Stmt::Loop { body, rest, .. } => {
                ended_names(body, out);
                s = rest;
            }
            c::Stmt::OpenAny { body, .. } => {
                ended_names(body, out);
                return;
            }
            c::Stmt::Var { rest, .. }
            | c::Stmt::Assign { rest, .. }
            | c::Stmt::LetE { rest, .. }
            | c::Stmt::Unpack { rest, .. }
            | c::Stmt::Destruct { rest, .. }
            | c::Stmt::Pack { rest, .. }
            | c::Stmt::Select { rest, .. }
            | c::Stmt::SelectVal { rest, .. }
            | c::Stmt::Clear { rest, .. }
            | c::Stmt::Bind { rest, .. }
            | c::Stmt::Hold { rest, .. }
            | c::Stmt::HoldCall { rest, .. }
            | c::Stmt::Release { rest, .. }
            | c::Stmt::Enter { rest, .. } => s = rest,
            _ => return,
        }
    }
}

/// Lower one instance: the work item. `shared` says to compile a generic
/// function at its type arguments as an adapter to its shared body.
pub(crate) fn lower(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    match &*inst.key {
        InstanceKey::Shared(_) => return shared::lower_shared(cx, inst),
        InstanceKey::Thunk {
            r#trait, member, ..
        } => return shared::lower_thunk(cx, inst, r#trait, member),
        InstanceKey::Entry {
            r#trait, member, ..
        } => return shared::lower_entry(cx, inst, r#trait, member),
        InstanceKey::Uncalled { r#trait, member } => {
            return shared::lower_uncalled(cx, inst, r#trait, member);
        }
        InstanceKey::Glue(_) => return lower_glue(cx, inst),
        InstanceKey::CResult { .. } => return result::lower(cx, inst),
        InstanceKey::Rust { .. } => return rust::lower_import(cx, inst),
        InstanceKey::RustDrop(_) => return rust::lower_drop(cx, inst),
        InstanceKey::RustUses { .. } => return rust::lower_use(cx, inst),
        InstanceKey::ForeignCall(_) => return lower_foreign_call(cx, inst),
        InstanceKey::RecordDrop(_) => return lower_record_drop(cx, inst),
        InstanceKey::EnumLayout => return Ok(enum_layout::lower(cx, inst)),
        InstanceKey::SharedNamedGlue(..)
        | InstanceKey::SharedTupleGlue(_)
        | InstanceKey::SharedArrayGlue(_) => {
            return shared::lower_shared_glue(cx, inst);
        }
        InstanceKey::Function { .. } => {}
    }
    let sig = cx
        .signature(&inst.name)
        .ok_or_else(|| unsupported("a call of a function the program does not declare"))?;
    if sig.c_abi
        && cx
            .rust
            .is_some_and(|r| r.functions.contains_key(&*inst.name))
    {
        return rust::lower_call(cx, inst, &sig);
    }
    if cx.shares(&inst.name, &sig, &inst.types, &inst.evidence) {
        return shared::lower_adapter(cx, inst, &sig);
    }
    let s = bind(&sig.type_params, &inst.types)?;
    let evs = c::kernel::evidence_for(&sig.type_params, &inst.evidence);
    let closed = close_sig(cx, &sig, &s, &evs);
    let mut fx = Fx::new(cx, s);
    fx.params = sig.type_params.clone();
    fx.evs = evs;
    let mut params = vec![];
    let limits = limits(cx.st, &sig.needs);
    for (i, (written, (x, (mode, t)))) in sig.params.iter().zip(&closed.params).enumerate() {
        let first = params.len();
        fx.param_of(&sig, &closed, i, &mut params)?;
        if *mode == CMode::Mut && cx.may_overlap(&written.1.1, &fx.s, &fx.evs, &sig.type_params) {
            params[first..].iter_mut().for_each(|p| p.apart = false);
        }
        if *mode == CMode::Val
            && let Some((_, limits)) = limits.iter().find(|(y, _)| y == x)
            && let RTyKind::Int {
                bits,
                signed: false,
            }
            | RTyKind::Size {
                bits,
                signed: false,
            } = *cx.rty(t)?
        {
            params[first].limits = limits.within(IntegerValue::unsigned_max(bits));
        }
    }
    let result_rt = result_rty(cx, &closed.ret)?;
    let result = fx.type_id(result_rt);
    let body = match cx.body(&inst.name) {
        Some(b) => {
            ended_names(&b, &mut fx.ended);
            let named = fx.name_signature_pointers(&sig.needs, &b)?;
            let body = fx.block(&b)?;
            Some(if named.is_empty() {
                body
            } else {
                fx.emit(Stmt::Block([named, vec![body]].concat()))
            })
        }
        None => match fx.range_binding(&inst.name, &closed, &params, result)? {
            Some(b) => Some(b),
            None if let Some(body) = fx.foreign_binding(&inst.name, &closed, &params)? => {
                Some(body)
            }
            None if let Some(body) = fx.text_binding(&inst.name, &closed, &params)? => Some(body),
            None => match fx.thread_binding(&inst.name, &closed, &params, result)? {
                Some(b) => Some(b),
                None => fx.lifetime_binding(&inst.name, &sig, &closed, &params, result)?,
            },
        },
    };
    // foreign code calls the function that converts the result
    let converted = body.is_some() && result::converts(cx, &sig)?;
    let linkage = if sig.c_abi && !converted {
        crate::Linkage::C
    } else {
        crate::Linkage::Internal
    };
    let imported = sig.c_abi && body.is_none() && !inst.types.is_empty();
    let mut lowered = fx.finish(instance_name(inst), linkage, params, result, body);
    lowered.slots.imported = imported.then(|| inst.name.to_string());
    Ok(lowered)
}

/// The function that calls through a pointer of an `extern fn` type: it takes
/// the address, then what the pointer's type takes.
fn lower_foreign_call(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let [t @ Ty::ExternFn { modes, params, ret }] = &inst.types[..] else {
        return Err(unsupported("a call through a value not a function pointer"));
    };
    let mut by_value = modes.iter().zip(params).filter(|(m, _)| **m == CMode::Val);
    if by_value.any(|(_, t)| matches!(t, Ty::Float { .. })) || matches!(**ret, Ty::Float { .. }) {
        return Err(unsupported("a call that passes a float with the C ABI"));
    }
    let mut fx = Fx::new(cx, vec![]);
    let mut taken = vec![];
    fx.param("$function", CMode::Val, t, &mut taken)?;
    for (i, (mode, t)) in modes.iter().zip(params).enumerate() {
        // C passes nothing for a right (`foreign.callback.pointer`)
        if !cx.rty(t)?.is_runtime() {
            continue;
        }
        let x = format!("${i}");
        if address_behind(cx, *mode, t)? {
            fx.address_param(&x, *mode, t, &mut taken)?;
        } else {
            fx.param(&x, *mode, t, &mut taken)?;
        }
    }
    let result = cx.rty(ret)?;
    let result = fx.type_id(result);
    Ok(fx.finish(
        instance_name(inst),
        crate::Linkage::Through,
        taken,
        result,
        None,
    ))
}

/// Whether a pointer of an `extern fn` type passes a parameter of the type `t`
/// as one address (`foreign.callback.type`): it does for whatever lies behind
/// `&` and `&mut`, but not for a slice or a text, which has a length too.
fn address_behind(cx: &Cx<'_>, mode: CMode, t: &Ty) -> Result<bool> {
    Ok(mode != CMode::Val && !cx.descriptor(t)?)
}

/// Whether a C function takes one address for a parameter of the declared type
/// `t`, whatever that type is at a call (`foreign.callback`): behind `&` and
/// `&mut`, one of a type parameter, which may have no bytes, or a tuple, of which
/// a function of Proverb takes the address of each part.
fn one_address(mode: CMode, t: &Ty) -> bool {
    mode != CMode::Val && matches!(t, Ty::Param { .. } | Ty::Tuple { .. })
}

// The trusted, bodyless `range_slice` and `range_slice_mut` of
// `foundation::corp`, which `std::mem` names too
// (`mem.trusted`): the pointer and the number of cells after it, as a slice.
impl Fx<'_, '_> {
    fn range_binding(
        &mut self,
        name: &str,
        sig: &RuntimeSig,
        params: &[Param],
        result: TypeId,
    ) -> Result<Option<StmtId>> {
        let exclusive = match name {
            "foundation::corp::range_slice" => false,
            "foundation::corp::range_slice_mut" => true,
            _ => return Ok(None),
        };
        let FnResult::Places { components } = &sig.ret else {
            return Err(unsupported("a range of cells that yields no place"));
        };
        // the claim and the values are not there at run time
        let ([cells, count], [(mutable, target @ Ty::Slice { elem })]) =
            (params, components.as_slice())
        else {
            return Err(unsupported("a range of cells of another form"));
        };
        let pointer = RTy::ptr(self.rty(elem)?);
        if *mutable != exclusive
            || self.types[self.locals[cells.local.0].ty.0] != pointer
            || self.types[result.0] != self.rty(target)?
        {
            return Err(unsupported("a range of cells of another type"));
        }
        let slice = Place::local(self.temp(self.rty(target)?));
        let start = self.stmts.len();
        self.emit(Stmt::Assign(
            slice.clone(),
            Value::Range(
                Place::local(cells.local),
                Index::Literal(0),
                Index::Local(count.local),
            ),
        ));
        self.emit(Stmt::Return(Operand::Read(slice)));
        Ok(Some(self.emit(Stmt::Block(
            (start..self.stmts.len()).map(StmtId).collect(),
        ))))
    }
}

// The trusted, bodyless functions of `std::task` (`trusted.waiting`), and
// `start` and `wait` of `std::thread` (`trusted.threads`). The system takes and gives one pointer, which is what
// the box of a job and that of a result are at run time.
impl Fx<'_, '_> {
    fn thread_binding(
        &mut self,
        name: &str,
        sig: &RuntimeSig,
        params: &[Param],
        result: TypeId,
    ) -> Result<Option<StmtId>> {
        let invalid = || unsupported("a thread's function of another form");
        let read = |id| Operand::Read(Place::local(id));
        let start = self.stmts.len();
        match name {
            "std::thread::start" => {
                let [run, job] = params else {
                    return Err(invalid());
                };
                let [(_, (_, _)), (_, (_, job_ty)), ..] = sig.params.as_slice() else {
                    return Err(invalid());
                };
                let FnResult::Owned { ty } = &sig.ret else {
                    return Err(invalid());
                };
                let variants = self.cx.enum_variants(ty)?;
                let variant = |of: &str| {
                    let at = variants.iter().position(|(v, _)| v == of)?;
                    let [held] = variants[at].1.as_slice() else {
                        return None;
                    };
                    Some((at, held))
                };
                let (Some((ok, running)), Some((err, _))) = (variant("Ok"), variant("Err")) else {
                    return Err(invalid());
                };
                let (wraps, pointer) = self.one_pointer(job_ty)?;
                let at = (wraps.iter()).fold(Place::local(job.local), |at, _| at.field(0));
                let thread = self.temp(pointer);
                self.emit(Stmt::Assign(
                    Place::local(thread),
                    Value::StartThread(read(run.local), Operand::Read(at)),
                ));
                let failed = self.temp(RTy::bool());
                self.emit(Stmt::Assign(
                    Place::local(failed),
                    Value::IsNull(read(thread)),
                ));
                let started = self.wrapped(running, thread)?;
                let out = self.temp(self.types[result.0]);
                let refused = Value::Enum(result.0, err, vec![read(job.local)]);
                let refused = self.emit(Stmt::Assign(Place::local(out), refused));
                let running = Value::Enum(result.0, ok, vec![read(started)]);
                let running = self.emit(Stmt::Assign(Place::local(out), running));
                self.branch_arms.extend([refused.0, running.0]);
                self.emit(Stmt::If(read(failed), refused, running));
                self.emit(Stmt::Return(read(out)));
            }
            "std::thread::wait" => {
                let ([thread], [(_, (_, ty)), ..]) = (params, sig.params.as_slice()) else {
                    return Err(invalid());
                };
                let FnResult::Owned { ty: out } = &sig.ret else {
                    return Err(invalid());
                };
                let (wraps, pointer) = self.one_pointer(ty)?;
                let at = (wraps.iter()).fold(Place::local(thread.local), |at, _| at.field(0));
                let given = self.temp(pointer);
                self.emit(Stmt::Assign(
                    Place::local(given),
                    Value::JoinThread(Operand::Read(at)),
                ));
                let out = self.wrapped(out, given)?;
                self.emit(Stmt::Return(read(out)));
            }
            "std::task::sleep" | "std::task::sleep_at" => {
                let [at, old, ..] = params else {
                    return Err(invalid());
                };
                self.emit(Stmt::Wait(read(at.local), read(old.local)));
                self.emit(Stmt::Return(Operand::Unit));
            }
            "std::task::wake_first" | "std::task::wake_every" => {
                let [at] = params else {
                    return Err(invalid());
                };
                self.emit(Stmt::Wake {
                    at: read(at.local),
                    all: name == "std::task::wake_every",
                });
                self.emit(Stmt::Return(Operand::Unit));
            }
            _ => return Ok(None),
        }
        // the arms of an `if` are statements of their own
        let body = (start..self.stmts.len()).map(StmtId);
        let body = body.filter(|s| !self.branch_arms.contains(&s.0)).collect();
        Ok(Some(self.emit(Stmt::Block(body))))
    }

    /// The structs around the one pointer that a value of this type is, from
    /// the outside, and the pointer's type.
    fn one_pointer(&mut self, ty: &Ty) -> Result<(Vec<Ty>, RTy)> {
        let mut wraps = vec![];
        let mut at = ty.clone();
        while !matches!(at, Ty::Ptr { .. }) {
            let mut held = vec![];
            for (_, field) in self.cx.struct_fields(&at)? {
                if self.rty(&field)?.is_runtime() {
                    held.push(field);
                }
            }
            let [only] = held.as_slice() else {
                return Err(unsupported("a value that is more than one pointer"));
            };
            wraps.push(std::mem::replace(&mut at, only.clone()));
        }
        Ok((wraps, self.rty(&at)?))
    }

    /// This pointer as a value of the type `ty`, which is one at run time.
    fn wrapped(&mut self, ty: &Ty, pointer: LocalId) -> Result<LocalId> {
        let (wraps, to) = self.one_pointer(ty)?;
        let mut held = self.temp(to);
        let to = self.type_id(to);
        self.emit(Stmt::Assign(
            Place::local(held),
            Value::PointerCast(Operand::Read(Place::local(pointer)), to),
        ));
        for ty in wraps.iter().rev() {
            let rt = self.rty(ty)?;
            let outer = self.temp(rt);
            let id = self.type_id(rt);
            self.emit(Stmt::Assign(
                Place::local(outer),
                Value::Struct(id.0, vec![Operand::Read(Place::local(held))]),
            ));
            held = outer;
        }
        Ok(held)
    }
}

// Runtime implementations of the trusted, bodyless declarations
// in std/lifetime. Selection uses the declaration, never the caller's
// syntax. Only the pointer survives erasure of Ref's captured model.
impl Fx<'_, '_> {
    fn lifetime_binding(
        &mut self,
        name: &str,
        decl: &c::FnSig,
        sig: &RuntimeSig,
        params: &[Param],
        result: TypeId,
    ) -> Result<Option<StmtId>> {
        const NEW: &str = "std::lifetime::new";
        const END: &str = "std::lifetime::end";
        const LEND: &str = "std::lifetime::lend_shared";
        const READ: &str = "std::lifetime::read";
        const DEREF: &str = "$ref.deref";
        const LEND_MUT: &str = "std::lifetime::lend_exclusive";
        const DEREF_MUT: &str = "$ref_mut.deref_mut";
        const READ_MUT: &str = "$ref_mut.deref";
        const FREEZE: &str = "$ref_mut.freeze";
        if self.lend_view(name)? {
            // `Lend::lend` and `LendMut::lend_mut`: the held place itself,
            // seen as a `Lending` of it at the same address (`life.lend`)
            let [param] = params else {
                return Err(unsupported("a lent place with no run-time value"));
            };
            let start = self.stmts.len();
            let held = &sig.params[0].1.1;
            let view = Place::local(self.temp(self.types[result.0]));
            let value = if self.cx.descriptor(held)? {
                // the same descriptor, inside the view
                Value::Struct(result.0, vec![Operand::Read(Place::local(param.local))])
            } else {
                let pointer = RTy::ptr(self.rty(held)?);
                let ptr = Place::local(self.temp(pointer));
                self.emit(Stmt::Assign(
                    ptr.clone(),
                    Value::Address(Place::local(param.local)),
                ));
                // the same address, as a pointer to the view
                Value::PointerCast(Operand::Read(ptr), result)
            };
            self.emit(Stmt::Assign(view.clone(), value));
            self.emit(Stmt::Return(Operand::Read(view)));
            return Ok(Some(self.emit(Stmt::Block(
                (start..self.stmts.len()).map(StmtId).collect(),
            ))));
        }
        // The `Alive` a lifetime operation takes or gives is Phantom: only
        // the place or the reference is a runtime parameter.
        let alive = |ty: &Ty| {
            matches!(ty, Ty::Named { name, indices, .. }
                if name == "std::lifetime::Alive" && indices.len() == 1)
        };
        // `New` and `End` give and take that capability alone
        if matches!(name, NEW | END) {
            let FnResult::Owned { ty } = &sig.ret else {
                return Err(unsupported("invalid lifetime binding"));
            };
            let expected = match (name, sig.params.as_slice(), ty) {
                (NEW, [], Ty::Tuple { elems, .. }) => {
                    decl.results == 1
                        && matches!(elems.as_slice(), [unit, a] if *unit == Ty::unit() && alive(a))
                }
                (END, [(_, (CMode::Val, a))], ty) => alive(a) && *ty == Ty::unit(),
                _ => false,
            };
            let plain = decl.type_params.is_empty()
                && !decl.c_abi
                && !decl.erased
                && sig.intrinsic.is_none()
                && decl.needs.is_empty();
            if !expected || !plain || !params.is_empty() {
                return Err(unsupported("invalid lifetime binding"));
            }
            // what they return has no runtime part but `()`
            let ty = ty.clone();
            let start = self.stmts.len();
            let Some(value) = self.zero(&ty)? else {
                return Err(unsupported("invalid lifetime binding"));
            };
            let out = Place::local(self.temp(self.rty(&ty)?));
            self.emit(Stmt::Assign(out.clone(), value));
            self.emit(Stmt::Return(Operand::Read(out)));
            let body = (start..self.stmts.len()).map(StmtId).collect();
            return Ok(Some(self.emit(Stmt::Block(body))));
        }
        // Whether the reference is a `RefMut`. One held by `&` yields a
        // read-only place.
        let exclusive = matches!(name, LEND_MUT | DEREF_MUT | READ_MUT | FREEZE);
        let deref = matches!(name, DEREF | DEREF_MUT | READ_MUT);
        if !exclusive && !matches!(name, LEND | READ | DEREF) {
            return Ok(None);
        }
        let invalid = || unsupported("invalid lifetime binding");
        let output = match &sig.ret {
            FnResult::Owned { ty } if !deref => ty,
            FnResult::Places { components } if deref => {
                let [(mutable, ty)] = components.as_slice() else {
                    return Err(invalid());
                };
                if *mutable != (name == DEREF_MUT) {
                    return Err(invalid());
                }
                ty
            }
            _ => return Err(invalid()),
        };
        let ([param], [t]) = (params, decl.type_params.as_slice()) else {
            return Err(invalid());
        };
        if decl.c_abi || decl.erased || decl.intrinsic.is_some() || !decl.needs.is_empty() {
            return Err(invalid());
        }
        let ps: Vec<(CMode, &Ty)> = sig.params.iter().map(|q| (q.1.0, &q.1.1)).collect();
        let (reference, pointee, entered) = match (name, ps.as_slice()) {
            (LEND, [(CMode::Shr, input), (CMode::Shr, a)])
            | (LEND_MUT, [(CMode::Mut, input), (CMode::Shr, a)])
                if alive(a) =>
            {
                (output, *input, true)
            }
            (DEREF_MUT, [(CMode::Mut, input), (CMode::Shr, a)])
            | (READ_MUT, [(CMode::Shr, input), (CMode::Shr, a)])
                if alive(a) =>
            {
                (*input, output, false)
            }
            (FREEZE, [(CMode::Val, input)]) => {
                let Ty::Named {
                    name,
                    args,
                    indices,
                    ..
                } = output
                else {
                    return Err(invalid());
                };
                if name != "std::lifetime::Ref"
                    || args.len() != 1
                    || !matches!(input, Ty::Named {indices:i,..} if i==indices)
                {
                    return Err(invalid());
                }
                (*input, &args[0], false)
            }
            (READ | DEREF, [(CMode::Val, input), (CMode::Shr, a)])
                if (name == DEREF || t.copy) && alive(a) =>
            {
                (*input, output, false)
            }
            _ => return Err(invalid()),
        };
        if !matches!(reference, Ty::Named {name, args, ..} if name == (if exclusive {"std::lifetime::RefMut"} else {"std::lifetime::Ref"}) && args.as_slice() == std::slice::from_ref(pointee))
        {
            return Err(invalid());
        }
        let descriptor = self.cx.descriptor(pointee)?;
        let pointer = if descriptor {
            self.rty(pointee)?
        } else {
            RTy::ptr(self.rty(pointee)?)
        };
        let mut fields = vec![];
        for (_, ty) in self.cx.struct_fields(reference)? {
            let field = self.rty(&ty)?;
            if field.is_runtime() {
                fields.push(field);
            }
        }
        if fields.as_slice() != std::slice::from_ref(&pointer) {
            return Err(invalid());
        }
        let start = self.stmts.len();
        let arg = Place::local(param.local);
        let ptr = Place::local(self.temp(pointer));
        let value = if name == FREEZE {
            let r = Place::local(self.temp(self.rty(output)?));
            self.emit(Stmt::Assign(
                r.clone(),
                Value::Struct(result.0, vec![Operand::Read(arg.field(0))]),
            ));
            Operand::Read(r)
        } else if deref {
            // Yield the held address. Loading the referent here would
            // copy a possibly linear value and break place identity.
            Operand::Read(arg.field(0))
        } else if entered {
            let address = if descriptor {
                Value::Use(Operand::Read(arg))
            } else {
                Value::Address(arg)
            };
            self.emit(Stmt::Assign(ptr.clone(), address));
            let r = Place::local(self.temp(self.rty(reference)?));
            self.emit(Stmt::Assign(
                r.clone(),
                Value::Struct(result.0, vec![Operand::Read(ptr)]),
            ));
            Operand::Read(r)
        } else {
            self.emit(Stmt::Assign(
                ptr.clone(),
                Value::Use(Operand::Read(arg.field(0))),
            ));
            Operand::Read(ptr.deref())
        };
        self.emit(Stmt::Return(value));
        Ok(Some(self.emit(Stmt::Block(
            (start..self.stmts.len()).map(StmtId).collect(),
        ))))
    }
}

// The trusted, bodyless accessors of std's `Foreign` (`foreign.own`): the place
// its pointer leads to.
impl Fx<'_, '_> {
    fn foreign_binding(
        &mut self,
        name: &str,
        sig: &RuntimeSig,
        params: &[Param],
    ) -> Result<Option<StmtId>> {
        let mode = match name {
            "$foreign.get" => CMode::Shr,
            "$foreign.get_mut" => CMode::Mut,
            _ => return Ok(None),
        };
        let invalid = || unsupported("invalid accessor of an owned foreign object");
        let ([param], [(_, (held, own))], FnResult::Places { components }) =
            (params, sig.params.as_slice(), &sig.ret)
        else {
            return Err(invalid());
        };
        let [(mutable, target)] = components.as_slice() else {
            return Err(invalid());
        };
        if *held != mode
            || *mutable != (mode == CMode::Mut)
            || !matches!(own, Ty::Named { name, args, .. }
                if name == "std::ffi::Foreign" && args.as_slice() == std::slice::from_ref(target))
            || self.cx.descriptor(target)?
        {
            return Err(invalid());
        }
        let pointer = RTy::ptr(self.rty(target)?);
        let mut fields = vec![];
        for (_, ty) in self.cx.struct_fields(own)? {
            let field = self.rty(&ty)?;
            if field.is_runtime() {
                fields.push(field);
            }
        }
        if fields.as_slice() != std::slice::from_ref(&pointer) {
            return Err(invalid());
        }
        // The struct is the held address at run time (`StructDecl::owns_foreign`),
        // and the object itself is not read.
        let held = Place::local(param.local);
        Ok(Some(self.emit(Stmt::Return(Operand::Read(held)))))
    }
}

// The trusted, bodyless views between std's `CStr` and its bytes
// (`foreign.borrow.text`). At run time a text is the address of its first byte.
impl Fx<'_, '_> {
    fn text_binding(
        &mut self,
        name: &str,
        sig: &RuntimeSig,
        params: &[Param],
    ) -> Result<Option<StmtId>> {
        let to_text = match name {
            "$c.str.from_bytes" => true,
            "$c.str.first_bytes" => false,
            _ => return Ok(None),
        };
        let invalid = || unsupported("invalid view of a C string");
        let FnResult::Places { components } = &sig.ret else {
            return Err(invalid());
        };
        let [(false, target)] = components.as_slice() else {
            return Err(invalid());
        };
        let start = self.stmts.len();
        let bytes = shared::byte_ptr();
        let held = |p: &Param| Place::local(p.local);
        let value = match (to_text, params) {
            // a text has a byte, its zero
            (true, [slice]) => {
                let first = Place::local(self.temp(bytes));
                let place = held(slice).element(Index::Literal(0));
                self.emit(Stmt::Assign(first.clone(), Value::Address(place)));
                let pointer = RTy::ptr(self.rty(target)?);
                let to = self.type_id(pointer);
                let text = Place::local(self.temp(pointer));
                let cast = Value::PointerCast(Operand::Read(first), to);
                self.emit(Stmt::Assign(text.clone(), cast));
                text
            }
            (false, [text, count]) if self.cx.descriptor(target)? => {
                let whole = RTy::ptr(self.types[self.locals[text.local.0].ty.0]);
                let address = Place::local(self.temp(whole));
                self.emit(Stmt::Assign(address.clone(), Value::Address(held(text))));
                let to = self.type_id(bytes);
                let first = Place::local(self.temp(bytes));
                let cast = Value::PointerCast(Operand::Read(address), to);
                self.emit(Stmt::Assign(first.clone(), cast));
                let slice = Place::local(self.temp(self.rty(target)?));
                let range = Value::Range(first, Index::Literal(0), Index::Local(count.local));
                self.emit(Stmt::Assign(slice.clone(), range));
                slice
            }
            _ => return Err(invalid()),
        };
        self.emit(Stmt::Return(Operand::Read(value)));
        Ok(Some(self.emit(Stmt::Block(
            (start..self.stmts.len()).map(StmtId).collect(),
        ))))
    }
}

impl Fx<'_, '_> {
    /// Whether `name` is std's trusted view of a held place as a lending of
    /// itself: a bodyless function of `std::lifetime` with one type
    /// parameter `T`, taking `&T` and yielding `&Lending<T>`, or `&mut T`
    /// and `&mut LendingMut<T>` (the derived `Lend` and `LendMut`). The
    /// declaration selects it, by its module and signature.
    fn lend_view(&self, name: &str) -> Result<bool> {
        let Some(sig) = self.cx.signature(name) else {
            return Ok(false);
        };
        if !name.starts_with("std::lifetime::")
            || sig.c_abi
            || sig.erased
            || sig.intrinsic.is_some()
            || !sig.needs.is_empty()
            // what it gives is a fact (`view.value === self`), erased; a
            // logical result would be no view
            || sig.results != 0
        {
            return Ok(false);
        }
        let ([t], [(_, (mode, Ty::Param { name: x, .. }))]) =
            (sig.type_params.as_slice(), sig.params.as_slice())
        else {
            return Ok(false);
        };
        let FnResult::Places { components } = &sig.ret else {
            return Ok(false);
        };
        let [
            (
                exclusive,
                Ty::Named {
                    name: view, args, ..
                },
            ),
        ] = components.as_slice()
        else {
            return Ok(false);
        };
        let wanted = match mode {
            CMode::Shr => "std::lifetime::Lending",
            CMode::Mut => "std::lifetime::LendingMut",
            CMode::Val => return Ok(false),
        };
        Ok(view == wanted
            && *exclusive == (mode == &CMode::Mut)
            && *x == t.name
            && matches!(args.as_slice(), [Ty::Param { name: a, .. }] if *a == t.name))
    }
}

/// The drop glue of a concrete type: `fn(x: &mut T)`, its body
/// [`Fx::glue_body`] followed by a return.
fn lower_glue(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let [t] = &*inst.types else {
        return Err(unsupported("drop glue of other than one type"));
    };
    let mut fx = Fx::new(cx, vec![]);
    let rt = fx.rty(t)?;
    let x = fx.new_local("x", rt);
    let params = vec![Param {
        local: x,
        mode: super::link::mode(CMode::Mut),
        limits: None,
        apart: true,
    }];
    let result = fx.type_id(RTy::unit());
    let work = match fx.package_drop(x, t)? {
        Some(work) => work,
        None => fx.glue_body(Place::local(x), t)?,
    };
    let ret = fx.emit(Stmt::Return(Operand::Unit));
    let body = fx.emit(Stmt::Block(vec![work, ret]));
    Ok(fx.finish(
        instance_name(inst),
        crate::Linkage::Internal,
        params,
        result,
        Some(body),
    ))
}

/// The drop entry of a concrete type's record, `fn(record: *u8, value:
/// *u8)`: the type's drop glue on the value, or nothing for the entry of
/// the types with no cleanup.
fn lower_record_drop(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let mut fx = Fx::new(cx, vec![]);
    let record = fx.new_local("record", shared::byte_ptr());
    let x = fx.new_local("x", shared::byte_ptr());
    let params = [record, x]
        .into_iter()
        .map(|local| Param {
            local,
            mode: Mode::Value,
            limits: None,
            apart: true,
        })
        .collect();
    let result = fx.type_id(RTy::unit());
    if let [t] = &*inst.types {
        let rt = fx.rty(t)?;
        let p = fx.typed_pointer(x, rt);
        let glue = fx.glue(t)?;
        let u = fx.temp(RTy::unit());
        fx.emit(Stmt::Assign(
            Place::local(u),
            Value::Call(glue, vec![Arg::Mutable(Place::local(p).deref())]),
        ));
    }
    fx.emit(Stmt::Return(Operand::Unit));
    let all = (0..fx.stmts.len()).map(StmtId).collect();
    let body = fx.emit(Stmt::Block(all));
    Ok(fx.finish(
        instance_name(inst),
        crate::Linkage::Internal,
        params,
        result,
        Some(body),
    ))
}

/// The IR operand of a runtime constant.
pub(crate) fn constant(c: &Const) -> Result<Operand> {
    Ok(match c {
        Const::Int {
            value,
            width,
            signed,
            ..
        } => {
            if !value.fits(*width, *signed) {
                return Err(unsupported("a constant out of its type's range"));
            }
            if *width == 32 && !*signed {
                Operand::U32(value.to_u128().and_then(|v| u32::try_from(v).ok()).unwrap())
            } else {
                Operand::Integer {
                    bits: *width,
                    signed: *signed,
                    value: if *signed {
                        IntegerValue::Signed(value.to_i128().unwrap())
                    } else {
                        IntegerValue::Unsigned(value.to_u128().unwrap())
                    },
                }
            }
        }
        Const::Bool { value } => Operand::Bool(*value),
        Const::Char { scalar } => Operand::Char(*scalar),
        Const::Unit => Operand::Unit,
        // Checked Core holds text only as a static's initializer.
        Const::Str { .. } => return Err(unsupported("a string constant as an operand")),
    })
}

#[test]
fn system_reservation_branches_once_and_keeps_only_the_pointer() {
    let mut st = c::new_store();
    // The corpus enum has None first. Lower by variant name, keeping the
    // assignments in the arms out of the straight-line statement list.
    let p = super::tests::corpus_program(
        &mut st,
        "memory-runs-a-store-into-a-block-aligned-for-less-is-stuck.accept.json",
    );
    let cx = Cx::new(
        &st,
        &p,
        proverb_target::Target::LITTLE_64,
        Default::default(),
    )
    .unwrap();
    let mut fx = Fx::new(&cx, vec![]);
    let ptr = Ty::Ptr {
        target: Box::new(Ty::Int {
            width: 8,
            signed: false,
            size: false,
        }),
    };
    let ghost = Ty::logical(c::LogicalTy::None);
    let data = Ty::Tuple {
        elems: vec![
            ghost.clone(),
            ghost.clone(),
            ghost.clone(),
            ptr,
            ghost.clone(),
            ghost,
        ]
        .into(),
        proofs: vec![5].into(),
    };
    let result = FnResult::Owned {
        ty: Ty::Named {
            name: "GOpt".into(),
            args: vec![data].into(),
            indices: vec![].into(),
            evidence: Default::default(),
        },
    };
    let args = [9, 64].map(|n| Arg::Value(cx.usize_const(n)));
    let op = c::Intrinsic::Mem {
        op: c::MemOp::ReserveSystem,
    };
    let value = fx.intrinsic(op, &[], &result, args.into()).unwrap();
    assert!(matches!(value, Value::Use(Operand::Read(_))));
    let mut chain = vec![];
    fx.flush(0, &mut chain);
    let [alloc, test, wrap, branch] = chain.as_slice() else {
        panic!()
    };
    assert!(matches!(
        fx.stmts[alloc.0],
        Stmt::Assign(_, Value::TryAlloc(..))
    ));
    assert!(matches!(
        fx.stmts[test.0],
        Stmt::Assign(_, Value::IsNull(_))
    ));
    assert!(
        matches!(&fx.stmts[wrap.0], Stmt::Assign(_, Value::Struct(_, args)) if args.len() == 1)
    );
    let Stmt::If(_, failed, success) = &fx.stmts[branch.0] else {
        panic!()
    };
    assert!(
        matches!(&fx.stmts[failed.0], Stmt::Assign(_, Value::Enum(_, 0, args)) if args.is_empty())
    );
    assert!(
        matches!(&fx.stmts[success.0], Stmt::Assign(_, Value::Enum(_, 1, args)) if args.len() == 1)
    );
}

/// The type of the pointer to a block that an operation gives.
fn block_pointer(ret: &FnResult) -> Result<&Ty> {
    let FnResult::Owned {
        ty: Ty::Tuple { elems, .. },
    } = ret
    else {
        return Err(unsupported("a block without a result tuple"));
    };
    elems
        .iter()
        .find(|t| matches!(t, Ty::Ptr { .. }))
        .ok_or_else(|| unsupported("a block without its pointer"))
}

#[test]
fn only_an_exact_runtime_forwarder_can_be_folded() {
    use serde_json::json;
    let a = json!({"param":{"name":"A"}});
    let b = json!({"param":{"name":"B"}});
    let sig: c::FnSig = serde_json::from_value(json!({
        "typeParams":[{"name":"A","bounds":[]},{"name":"B","bounds":[]}],
        "generic":[], "params":[["x",["val",a]]], "needs":[], "gives":[],
        "ret":{"owned":{"ty":b}}, "result":"r", "erased":false, "cAbi":false, "dropDef":false
    }))
    .unwrap();
    let mv = |x: &str| json!({"move":{"p":{"loc":{"x":x}}}});
    let make = |first: &serde_json::Value, input: &str, output: &str| -> c::Stmt {
        let call = json!({"call":{
            "f":{"callee":{"fn":{"g":"arbitrary"}},"types":[first,b],"indices":[]},
            "args":[{"val":{"o":mv(input)}}],"largs":[],"binds":[],"apart":[]
        }});
        let ret = json!({"ret":{"o":mv(output),"gives":[]}});
        let assign = json!({"assign":{"p":{"loc":{"x":"tmp"}},"r":call,"rest":ret}});
        serde_json::from_value(json!({"var":{"x":"tmp","ty":b,"rest":assign}})).unwrap()
    };
    let body = make(&a, "x", "tmp");
    assert_eq!(forwarded_move(&sig, &body), Some("arbitrary"));
    let mut store = c::new_store();
    let post = c::terms::mk::var(&mut store, "post");
    let with_indices = |indices| {
        let mut selected = body.clone();
        let c::Stmt::Var { rest, .. } = &mut selected else {
            unreachable!()
        };
        let c::Stmt::Assign {
            r: c::RVal::Call { f, .. },
            ..
        } = rest.as_mut()
        else {
            unreachable!()
        };
        f.indices = indices;
        selected
    };
    assert_eq!(
        forwarded_move(&sig, &with_indices(vec![post].into())),
        Some("arbitrary")
    );
    assert_eq!(
        forwarded_move(&sig, &with_indices(vec![post, post].into())),
        None
    );
    let binding = c::Stmt::LetE {
        x: "snapshot".into(),
        ty: c::LogicalTy::Ty {
            r#type: c::terms::mk::c(&mut store, "Nat", &[]),
        },
        value: c::terms::mk::nat(&mut store, 0),
        rest: Box::new(body.clone()),
    };
    assert_eq!(forwarded_move(&sig, &binding), Some("arbitrary"));
    for changed in [
        make(&b, "x", "tmp"),
        make(&a, "other", "tmp"),
        make(&a, "x", "x"),
        c::Stmt::Var {
            x: "extra".into(),
            ty: Ty::Bool,
            rest: Box::new(body),
        },
    ] {
        assert_eq!(forwarded_move(&sig, &changed), None);
    }
}
