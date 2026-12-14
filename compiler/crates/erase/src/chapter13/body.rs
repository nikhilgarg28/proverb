//! One function instance, lowered: the work item of erasure.
//!
//! The lowered function refers to types and callees through tables of its
//! own ([`Lowered::types`], [`Lowered::callees`]); `link` maps them to the
//! program's. A `TypeId` in the function, and the struct or enum index of a
//! `Value::Struct` or `Value::Enum`, is an index into `types`; the function
//! index of a `Value::Call` or `Operand::Function` is an index into
//! `callees`.

use proverb_core::chapter13::{self as c, Arg as CArg, Callee, Const, FnResult, Mode as CMode, Ty};
use proverb_core::intern::FxMap;

mod shared;

use super::ty::{RTy, Subst, bind};
use super::{Cx, Instance, Kind, trait_decl, unsupported};
use crate::ir::*;
use crate::{IntegerValue, Result};
pub(crate) use shared::{byte_ptr, forced_specialize, thunk_abi};

pub(crate) struct Lowered {
    pub(crate) function: Function,
    pub(crate) types: Vec<RTy>,
    pub(crate) callees: Vec<Instance>,
    /// The member tables it refers to, by trait and concrete type: a static
    /// past the program's own, `Root::Static(statics + k)`, is the `k`th.
    pub(crate) tables: Vec<(super::Table, Ty)>,
}

/// What a name stands for.
#[derive(Debug, Clone)]
enum Bind {
    /// A place of this type.
    Place(Place, Ty),
    /// A borrowed tuple: one place per component, none for a logical one.
    Split(Vec<Option<Place>>, Ty),
    /// Something of a logical type.
    Erased(Ty),
    /// In a shared body, a place of a type that mentions a type parameter:
    /// the local holding its address (`shared`).
    Dyn(LocalId, Ty),
}

/// A place of the core, lowered.
enum PlaceL {
    Whole(Place, Ty),
    Split(Vec<Option<Place>>, Ty),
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
    s: Subst,
    locals: Vec<Local>,
    stmts: Vec<Stmt>,
    types: Vec<RTy>,
    type_ids: FxMap<RTy, usize>,
    callees: Vec<Instance>,
    callee_ids: FxMap<(String, Vec<RTy>), usize>,
    names: FxMap<String, Bind>,
    labels: FxMap<String, usize>,
    next_label: usize,
    /// Set when lowering a shared body.
    shared: Option<shared::Shared>,
    /// The type parameters a shared body keeps, whose bounds may fix their
    /// associated types; none in a body at closed types.
    scope: Vec<c::TyParam>,
    /// The member tables the function refers to: a static past the
    /// program's own, `Root::Static(statics + k)`, is the `k`th.
    tables: Vec<(super::Table, Ty)>,
}

fn tuple_index(f: &str) -> Result<usize> {
    f.parse()
        .map_err(|_| unsupported("a tuple component that is not a number"))
}

/// The position of `i` among the runtime entries before it.
fn runtime_position(rts: &[RTy], i: usize) -> usize {
    rts[..i].iter().filter(|t| t.is_runtime()).count()
}

/// Erase only the fresh temporary used to recheck a record's proof
/// fields. The checker has already validated the reconstruction. With
/// the exact same runtime fields in the same places and no intervening
/// step, the old and new representations are identical. Mirrors
/// `CoreSpec.Erase.repairRest`.
fn repaired_record(s: &c::Stmt) -> Option<&c::Stmt> {
    use c::Operand::{Copy, Move};
    use c::Place::{Field, Loc};
    use c::Stmt::{Assign, Clear, EndE, Var};

    let Var { x, rest, .. } = s else { return None };
    let Assign {
        p: Loc { x: tmp },
        r: c::RVal::Struct {
            fields, logical, ..
        },
        rest,
    } = rest.as_ref()
    else {
        return None;
    };
    let Clear {
        p: Loc { x: root },
        rest,
    } = rest.as_ref()
    else {
        return None;
    };
    let Assign {
        p: Loc { x: dst },
        r:
            c::RVal::Use {
                o: Copy { p: Loc { x: src } } | Move { p: Loc { x: src } },
            },
        rest,
    } = rest.as_ref()
    else {
        return None;
    };
    let EndE { x: last, rest } = rest.as_ref() else {
        return None;
    };
    (x == tmp
        && x == last
        && x == src
        && x != root
        && root == dst
        && !logical.is_empty()
        && fields.iter().all(|(name, op)| match op {
            Copy { p: Field { p, f } } | Move { p: Field { p, f } } => {
                f == name && matches!(p.as_ref(), Loc { x } if x == root)
            }
            _ => false,
        }))
    .then_some(rest.as_ref())
}

impl Fx<'_, '_> {
    fn emit(&mut self, s: Stmt) -> StmtId {
        self.stmts.push(s);
        StmtId(self.stmts.len() - 1)
    }

    fn type_id(&mut self, t: RTy) -> TypeId {
        if let Some(id) = self.type_ids.get(&t) {
            return TypeId(*id);
        }
        self.types.push(t.clone());
        self.type_ids.insert(t, self.types.len() - 1);
        TypeId(self.types.len() - 1)
    }

    fn rty(&self, t: &Ty) -> Result<RTy> {
        self.cx.rty(t)
    }

    fn close(&self, t: &Ty) -> Ty {
        self.cx.close_in(t, &self.s, &self.scope)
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
    fn callee(&mut self, name: &str, types: Vec<Ty>) -> Result<usize> {
        if self.cx.fns.get(name).is_some_and(|s| s.intrinsic.is_some()) {
            return Err(unsupported(
                "a primitive operation used as a function value",
            ));
        }
        let rts = types
            .iter()
            .map(|t| self.rty(t))
            .collect::<Result<Vec<_>>>()?;
        let key = (name.to_string(), rts);
        if let Some(id) = self.callee_ids.get(&key) {
            return Ok(*id);
        }
        self.callees.push(Instance {
            name: name.to_string(),
            types,
            key: key.clone(),
            kind: Kind::Instance,
        });
        self.callee_ids.insert(key, self.callees.len() - 1);
        Ok(self.callees.len() - 1)
    }

    // ---- places and operands ----

    fn place(&mut self, p: &c::Place) -> Result<PlaceL> {
        Ok(match p {
            c::Place::AnyPayload { .. } => return Err(unsupported("a trait value")),
            c::Place::Loc { x } => match self.names.get(x) {
                Some(Bind::Place(path, t)) => PlaceL::Whole(path.clone(), t.clone()),
                Some(Bind::Split(parts, t)) => PlaceL::Split(parts.clone(), t.clone()),
                Some(Bind::Erased(t)) => PlaceL::Erased(t.clone()),
                Some(Bind::Dyn(l, t)) => PlaceL::Dyn(*l, t.clone()),
                None => return Err(unsupported("a name bound by no statement")),
            },
            c::Place::Stat { x } => {
                let i = *self
                    .cx
                    .static_ids
                    .get(x.as_str())
                    .ok_or_else(|| unsupported("a static with no runtime value"))?;
                let decl = self.cx.statics[i].decl;
                if decl.mutable {
                    return Err(unsupported("a mutable static"));
                }
                match &decl.init {
                    // A `str` place is its bytes as a slice; the static
                    // stores them as an array.
                    Const::Str { value } => {
                        let tmp = self.temp(RTy::Str);
                        self.emit(Stmt::Assign(
                            Place::local(tmp),
                            Value::Range(
                                Place::static_(i),
                                Index::Literal(0),
                                Index::Literal(value.len() as u64),
                            ),
                        ));
                        PlaceL::Whole(Place::local(tmp), Ty::Str)
                    }
                    _ => PlaceL::Whole(Place::static_(i), decl.ty.clone()),
                }
            }
            c::Place::Field { p, f } => match self.place(p)? {
                PlaceL::Whole(
                    path,
                    Ty::Array {
                        elem,
                        len: c::Len::Lit { n },
                    },
                ) => {
                    let i = tuple_index(f)? as u64;
                    if i >= n {
                        return Err(unsupported("array component out of range"));
                    }
                    PlaceL::Whole(path.then(Proj::Element(Index::Literal(i))), *elem)
                }
                PlaceL::Dyn(
                    l,
                    Ty::Array {
                        elem,
                        len: c::Len::Lit { n },
                    },
                ) => {
                    let i = tuple_index(f)? as u64;
                    if i >= n {
                        return Err(unsupported("array component out of range"));
                    }
                    self.dyn_element(l, *elem, self.cx.usize_const(i))?
                }
                PlaceL::Whole(path, t) => self.field(path, &t, f)?,
                PlaceL::Dyn(l, t) => self.dyn_field(l, &t, f)?,
                PlaceL::Split(parts, t) => {
                    let i = tuple_index(f)?;
                    let Ty::Tuple { elems } = &t else {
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
                PlaceL::Erased(_) => PlaceL::Erased(Ty::Logical {
                    ty: c::LogicalTy::None,
                }),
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
                    return self.dyn_element(l, elem, ix);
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
            c::Place::Range { p, lo, hi, .. } => {
                let PlaceL::Whole(path, t) = self.place(p)? else {
                    return Err(unsupported("a range of a place that is not whole"));
                };
                let (slice, rt) = match &t {
                    Ty::Array { elem, .. } | Ty::Slice { elem } => (
                        Ty::Slice { elem: elem.clone() },
                        RTy::Slice(Box::new(self.rty(elem)?)),
                    ),
                    Ty::Str => (Ty::Str, RTy::Str),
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
            Ty::Tuple { elems } => (elems.clone(), tuple_index(f)?),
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

    fn dyn_element(&mut self, l: LocalId, elem: Ty, ix: Operand) -> Result<PlaceL> {
        let (size, _) = self.witness(&elem)?;
        let off = self.temp(self.cx.usize_rty());
        self.emit(Stmt::Assign(
            Place::local(off),
            Value::Prim(Op::Mul, Overflow::Proved, ix, size),
        ));
        self.dyn_part(l, Operand::Read(Place::local(off)), elem)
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
            _ => Err(unsupported("an index that is not an integer")),
        }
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
        Ok(match o {
            c::Operand::Copy { p } | c::Operand::Move { p } => match self.place(p)? {
                PlaceL::Whole(path, t) => {
                    if self.rty(&t)?.is_runtime() {
                        Some(Operand::Read(path.clone()))
                    } else {
                        None
                    }
                }
                PlaceL::Split(parts, t) => {
                    let rt = self.rty(&t)?;
                    let ops = parts
                        .iter()
                        .flatten()
                        .map(|p| Operand::Read(p.clone()))
                        .collect();
                    let tmp = self.temp(rt.clone());
                    let sid = self.type_id(rt).0;
                    self.emit(Stmt::Assign(Place::local(tmp), Value::Struct(sid, ops)));
                    Some(Operand::Read(Place::local(tmp)))
                }
                PlaceL::Payload(..) | PlaceL::DynPayload(..) => {
                    return Err(unsupported("a whole payload as a value"));
                }
                PlaceL::Erased(_) => None,
                PlaceL::Dyn(..) => {
                    return Err(unsupported(
                        "a value of a type parameter where a scalar is needed",
                    ));
                }
            },
            c::Operand::Const { c } => {
                // The program's type table holds every integer type an
                // operand has, even one no local has.
                if let Const::Int { width, signed, .. } = c {
                    self.type_id(RTy::Int {
                        bits: *width,
                        signed: *signed,
                    });
                }
                Some(constant(c)?)
            }
            c::Operand::FnAddr { g, types, .. } => {
                let types = types.iter().map(|t| self.close(t)).collect();
                Some(Operand::Function(self.callee(g, types)?))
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

    /// The function a target names, its type arguments, and its signature
    /// at them, or nothing for an erased function.
    fn target(&mut self, f: &c::Target) -> Result<Option<(String, Vec<Ty>, c::FnSig)>> {
        let types: Vec<Ty> = f.types.iter().map(|t| self.close(t)).collect();
        let (g, types) = match &f.callee {
            Callee::Fn { g } => (g.clone(), types),
            Callee::Member {
                r#trait, args, m, ..
            } => {
                let args: Vec<Ty> = args.iter().map(|t| self.close(t)).collect();
                member_fn(self.cx, r#trait, &args, m, types)?
            }
        };
        let Some(sig) = self.cx.fns.get(g.as_str()).copied() else {
            return Ok(None);
        };
        let s = bind(&sig.type_params, &types)?;
        let sig = close_sig_in(self.cx, sig, &s, &self.scope);
        Ok(Some((g, types, sig)))
    }

    /// The instance a target calls and its signature, or nothing for an
    /// erased function.
    fn resolve(&mut self, f: &c::Target) -> Result<Option<(usize, c::FnSig)>> {
        let Some((g, types, sig)) = self.target(f)? else {
            return Ok(None);
        };
        Ok(Some((self.callee(&g, types)?, sig)))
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

    fn arg(&mut self, mode: CMode, t: &Ty, a: &CArg, out: &mut Vec<Arg>) -> Result<()> {
        let lend = |p: Place| match mode {
            CMode::Mut => Arg::Mutable(p),
            _ => Arg::Shared(p),
        };
        match (mode, a) {
            (CMode::Val, CArg::Val { o }) => {
                if let Some(o) = self.operand(o)? {
                    out.push(Arg::Value(o));
                }
            }
            (CMode::Shr | CMode::Mut, CArg::Shrs { ps } | CArg::Muts { ps }) => {
                let Ty::Tuple { elems } = t else {
                    return Err(unsupported("a tuple of places for a parameter not a tuple"));
                };
                for (p, et) in ps.iter().zip(elems) {
                    if !self.rty(et)?.is_runtime() {
                        continue;
                    }
                    let PlaceL::Whole(path, _) = self.place(p)? else {
                        return Err(unsupported("a part of a tuple of places that is not whole"));
                    };
                    out.push(lend(path.clone()));
                }
            }
            (CMode::Shr | CMode::Mut, CArg::Shr { p } | CArg::Mut { p }) => {
                let place = self.place(p)?;
                match (t, place) {
                    (_, PlaceL::Erased(_)) => {}
                    (Ty::Tuple { elems }, PlaceL::Whole(path, _)) => {
                        let rts = elems
                            .iter()
                            .map(|t| self.rty(t))
                            .collect::<Result<Vec<_>>>()?;
                        for (i, rt) in rts.iter().enumerate() {
                            if rt.is_runtime() {
                                let at = path.clone().then(Proj::Field(runtime_position(&rts, i)));
                                out.push(lend(at.clone()));
                            }
                        }
                    }
                    (Ty::Tuple { .. }, PlaceL::Split(parts, _)) => {
                        for p in parts.iter().flatten() {
                            out.push(lend(p.clone()));
                        }
                    }
                    (_, PlaceL::Whole(path, pt)) => {
                        if self.rty(&pt)?.is_runtime() {
                            out.push(lend(path.clone()));
                        }
                    }
                    (_, PlaceL::Split(..) | PlaceL::Payload(..) | PlaceL::DynPayload(..)) => {
                        return Err(unsupported("lending a split place or a payload"));
                    }
                    (_, PlaceL::Dyn(..)) => {
                        return Err(unsupported("lending a place of a generic type"));
                    }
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

    /// The call's value, or nothing for a call of an erased function.
    fn call(&mut self, f: &c::Target, args: &[CArg]) -> Result<Option<Value>> {
        if let Some(v) = self.call_shared(f, args, None)? {
            return Ok(Some(v));
        }
        let Some((g, types, sig)) = self.target(f)? else {
            return Ok(None);
        };
        if sig.intrinsic == Some(c::Intrinsic::Drop) {
            return self.drop_call(&types, args).map(Some);
        }
        let args = self.args(&sig.params, args)?;
        if let Some(i) = sig.intrinsic {
            let ins: Vec<Ty> = sig.params.iter().map(|q| q.1.1.clone()).collect();
            return self.intrinsic(i, &ins, &sig.ret, args).map(Some);
        }
        Ok(Some(Value::Call(self.callee(&g, types)?, args)))
    }

    /// `drop<T>(move p)` at a concrete `T` (`core.ctx.drop`): a call of
    /// `T`'s drop glue on `p`, or nothing for a type with no cleanup.
    fn drop_call(&mut self, types: &[Ty], args: &[CArg]) -> Result<Value> {
        let (
            [t],
            [
                CArg::Val {
                    o: c::Operand::Move { p },
                },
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
        Ok(self.rty(t)?.is_runtime() && !self.cx.classes().plain(t))
    }

    /// The instance of the drop glue of the closed type `t`.
    fn glue(&mut self, t: &Ty) -> Result<usize> {
        let key = (crate::chapter13::GLUE.to_string(), vec![self.rty(t)?]);
        if let Some(id) = self.callee_ids.get(&key) {
            return Ok(*id);
        }
        self.callees.push(Instance {
            name: crate::chapter13::GLUE.to_string(),
            types: vec![t.clone()],
            key: key.clone(),
            kind: Kind::Glue,
        });
        self.callee_ids.insert(key, self.callees.len() - 1);
        Ok(self.callees.len() - 1)
    }

    /// The glue's work on the value at `p`, of the closed type `t` that has
    /// cleanup: its `Drop` implementation's function, which ends what of the
    /// value is left (`core.check.drop-def`); else the glue of each field or
    /// element that has cleanup, in order; for an enum, that of the fields of
    /// the variant it holds.
    fn glue_body(&mut self, p: Place, t: &Ty) -> Result<StmtId> {
        if self.cx.untagged_no_drop(t) {
            return Ok(self.emit(Stmt::Block(vec![])));
        }
        let unit = self.type_id(RTy::Tuple(vec![]));
        let call = |fx: &mut Self, f: usize, q: Place| {
            let u = fx.new_local(&format!("$u{}", fx.locals.len()), fx.types[unit.0].clone());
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
        let decl_drop = match t {
            Ty::Named { name, args, .. } => self
                .cx
                .p
                .structs
                .iter()
                .find(|d| d.name == *name)
                .map(|d| &d.drop)
                .or_else(|| {
                    self.cx
                        .p
                        .enums
                        .iter()
                        .find(|d| d.name == *name)
                        .map(|d| &d.drop)
                })
                .and_then(|d| d.clone())
                .map(|f| (f, args.clone())),
            _ => None,
        };
        if let Some((f, args)) = decl_drop {
            let id = self.callee(&f, args)?;
            return Ok(call(self, id, p));
        }
        if let Ty::Array { elem, len } = t {
            // Each element's glue, first to last, in a loop over the index.
            let c::Len::Lit { n } = len else {
                return Err(unsupported("an array whose length is a parameter"));
            };
            let g = self.glue(elem)?;
            let word = self.cx.usize_rty();
            let cx = self.cx;
            let word_const = |v: u64| cx.usize_const(v);
            let i = self.temp(word);
            let init = self.emit(Stmt::Assign(Place::local(i), Value::Use(word_const(0))));
            let done = self.temp(RTy::Bool);
            let test = self.emit(Stmt::Assign(
                Place::local(done),
                Value::Prim(
                    Op::Eq,
                    Overflow::Checked,
                    Operand::Read(Place::local(i)),
                    word_const(*n),
                ),
            ));
            let label = self.next_label;
            self.next_label += 1;
            let brk = self.emit(Stmt::Break(label));
            let stay = self.emit(Stmt::Block(vec![]));
            let exit = self.emit(Stmt::If(Operand::Read(Place::local(done)), brk, stay));
            let mut q = p.clone();
            q.path.push(Proj::Element(Index::Local(i)));
            let drop = call(self, g, q);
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
            let body = self.emit(Stmt::Block(vec![test, exit, drop, step]));
            let looped = self.emit(Stmt::Loop(label, body));
            return Ok(self.emit(Stmt::Block(vec![init, looped])));
        }
        let calls = match t {
            Ty::Tuple { elems } => parts(self, &p, elems, &Proj::Field)?,
            Ty::Named { .. } if self.cx.structs.contains_key(named(t)) => {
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
        let unsigned = RTy::Int {
            bits: w,
            signed: false,
        };
        let u32c = |n: u32| Operand::U32(n);
        // `o` as the unsigned integer of its bits.
        let bits_of = |fx: &mut Self, o: Operand| -> Operand {
            if !signed {
                return o;
            }
            let to = fx.type_id(unsigned.clone());
            let t = fx.temp(unsigned.clone());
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
            let t = fx.temp(unsigned.clone());
            fx.emit(Stmt::Assign(Place::local(t), v));
            let to = fx.type_id(RTy::Int { bits: w, signed });
            Value::Convert(Overflow::Wrapping, Operand::Read(Place::local(t)), to)
        };
        let tmp = |fx: &mut Self, rt: RTy, v: Value| -> Operand {
            let t = fx.temp(rt);
            fx.emit(Stmt::Assign(Place::local(t), v));
            Operand::Read(Place::local(t))
        };
        let u8t = RTy::Int {
            bits: 8,
            signed: false,
        };
        // The bytes of the unsigned `u`, least significant first.
        let to_bytes = |fx: &mut Self, u: Operand| -> Vec<Operand> {
            let to = fx.type_id(u8t.clone());
            (0..w / 8)
                .map(|k| {
                    let s = tmp(
                        fx,
                        unsigned.clone(),
                        Value::Prim(Op::Shr, Overflow::Wrapping, u.clone(), u32c(8 * k)),
                    );
                    tmp(fx, u8t.clone(), Value::Convert(Overflow::Wrapping, s, to))
                })
                .collect()
        };
        // The unsigned value whose bytes, least significant first, are `bs`.
        let from_bytes = |fx: &mut Self, bs: Vec<Operand>| -> Value {
            let to = fx.type_id(unsigned.clone());
            let mut acc: Option<Operand> = None;
            for (k, b) in bs.into_iter().enumerate() {
                let t = tmp(
                    fx,
                    unsigned.clone(),
                    Value::Convert(Overflow::Wrapping, b, to),
                );
                let s = tmp(
                    fx,
                    unsigned.clone(),
                    Value::Prim(Op::Shl, Overflow::Wrapping, t, u32c(8 * k as u32)),
                );
                acc = Some(match acc {
                    None => s,
                    Some(a) => tmp(
                        fx,
                        unsigned.clone(),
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
                        let n = tmp(
                            self,
                            RTy::Int {
                                bits: 32,
                                signed: false,
                            },
                            Value::Count(CountOp::Ones, u),
                        );
                        Value::Prim(Op::Sub, Overflow::Proved, u32c(w), n)
                    }
                    c::BitsOp::LeadingZeros => Value::Count(CountOp::LeadingZeros, u),
                    c::BitsOp::TrailingZeros => Value::Count(CountOp::TrailingZeros, u),
                    c::BitsOp::RotateLeft | c::BitsOp::RotateRight => {
                        let n = operands
                            .next()
                            .ok_or_else(|| unsupported("a rotation with no count"))?;
                        let u32t = RTy::Int {
                            bits: 32,
                            signed: false,
                        };
                        // `k = n % W` and `W - k`; shifts are exact, so a
                        // shift by `W` gives zero.
                        let k = tmp(
                            self,
                            u32t.clone(),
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
                            unsigned.clone(),
                            Value::Prim(first, Overflow::Wrapping, u.clone(), k),
                        );
                        let y = tmp(
                            self,
                            unsigned.clone(),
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
                    let arr = RTy::Array(Box::new(u8t.clone()), u64::from(w / 8));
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

    /// A primitive operation: its runtime arguments are its operands, and
    /// its proofs, if any, are erased already (`core.check.prim`).
    fn intrinsic(
        &mut self,
        i: c::Intrinsic,
        ins: &[Ty],
        ret: &FnResult,
        args: Vec<Arg>,
    ) -> Result<Value> {
        let operands = args
            .into_iter()
            .map(|a| match a {
                Arg::Value(o) => Ok(o),
                _ => Err(unsupported("a primitive operation on a borrowed place")),
            })
            .collect::<Result<Vec<_>>>()?;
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
        let (value_ty, pair) = match (overflowing, result_rty(self.cx, ret)?) {
            (false, rt) => (rt, None),
            (true, RTy::Tuple(ts)) if ts.len() == 2 => (ts[0].clone(), Some(RTy::Tuple(ts))),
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
        let to = self.type_id(value_ty.clone());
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
        let f = self.temp(RTy::Bool);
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
    /// result of an erased call.
    fn zero(&mut self, t: &Ty) -> Result<Option<Value>> {
        let rt = self.rty(t)?;
        Ok(match &rt {
            RTy::Erased => None,
            RTy::Tuple(ts) if ts.is_empty() => Some(Value::Use(Operand::Unit)),
            RTy::Tuple(_) => Some(Value::Struct(self.type_id(rt).0, vec![])),
            RTy::Named { .. } if self.cx.structs.contains_key(named(t)) => {
                if self
                    .cx
                    .struct_fields(t)?
                    .iter()
                    .any(|(_, ft)| self.rty(ft).is_ok_and(|r| r.is_runtime()))
                {
                    return Err(unsupported(
                        "an erased call whose result has runtime fields",
                    ));
                }
                Some(Value::Struct(self.type_id(rt).0, vec![]))
            }
            _ => return Err(unsupported("an erased call with a runtime result")),
        })
    }

    fn value(&mut self, r: &c::RVal, t: &Ty) -> Result<Option<Value>> {
        Ok(match r {
            c::RVal::AnyMk { .. } => return Err(unsupported("a trait value")),
            // The companion contains only empty slots. No payload to read
            // or store, including when the destination already exists.
            c::RVal::PartialEmpty { .. } => None,
            c::RVal::Partible { o, ty, proof } => {
                let a = if proof.is_some() {
                    self.close(&Ty::Assoc {
                        r#trait: c::kernel::PARTIBLE.to_string(),
                        name: "Partial".into(),
                        args: vec![ty.clone()],
                        indices: vec![],
                    })
                } else {
                    self.close(ty)
                };
                if matches!(&a,Ty::Named{name,..} if name == c::kernel::SLOT) {
                    // Scalar payloads need the normal variant lowering,
                    // including when the payload has zero runtime fields.
                    if proof.is_none() {
                        let ops = self.operands(std::slice::from_ref(o))?;
                        let rt = self.rty(&a)?;
                        Some(Value::Enum(self.type_id(rt).0, 1, ops))
                    } else {
                        let (c::Operand::Copy { p } | c::Operand::Move { p }) = o else {
                            return Err(unsupported("a slot without a place"));
                        };
                        let payload = c::Place::Payload {
                            p: Box::new(p.clone()),
                            variant: "Full".into(),
                        };
                        let p = c::Place::Field {
                            p: Box::new(payload),
                            f: "0".to_string(),
                        };
                        self.operand(&c::Operand::Move { p })?.map(Value::Use)
                    }
                } else {
                    self.operand(o)?.map(Value::SlotArray)
                }
            }
            c::RVal::SlotArray { o, .. } => self.operand(o)?.map(Value::SlotArray),
            c::RVal::Use { o } => self.operand(o)?.map(Value::Use),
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
                let rt = self.rty(&ty)?;
                Some(Value::Struct(self.type_id(rt).0, ops))
            }
            c::RVal::Variant { ty, v, fields, .. } => {
                let ty = self.close(ty);
                let variants = self.cx.enum_variants(&ty)?;
                let vi = variants
                    .iter()
                    .position(|(n, _)| n == v)
                    .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
                let ops = self.operands(fields)?;
                let rt = self.rty(&ty)?;
                Some(Value::Enum(self.type_id(rt).0, vi, ops))
            }
            c::RVal::Tuple { elems } => {
                let rt = self.rty(t)?;
                if elems.is_empty() {
                    Some(Value::Use(Operand::Unit))
                } else {
                    let ops = self.operands(elems)?;
                    Some(Value::Struct(self.type_id(rt).0, ops))
                }
            }
            c::RVal::Array { elems, .. } => Some(Value::Array(self.operands(elems)?)),
            // The operand was evaluated even at length zero. Runtime
            // repetition starts by writing element zero, so use the
            // existing empty array literal when there are no elements.
            c::RVal::Repeated { o, .. } => match self.operand(o)? {
                Some(_)
                    if matches!(
                        t,
                        Ty::Array {
                            len: c::Len::Lit { n: 0 },
                            ..
                        }
                    ) =>
                {
                    Some(Value::Array(vec![]))
                }
                Some(o) => Some(Value::ArrayRepeat(o)),
                None => return Err(unsupported("an array of logical values")),
            },
            c::RVal::ConstLen { n } => {
                let Ty::ConstLen {
                    len: c::Len::Lit { n },
                } = self.close(&Ty::ConstLen { len: n.clone() })
                else {
                    return Err(unsupported("an open const usize"));
                };
                Some(Value::Use(self.cx.usize_const(n)))
            }
            c::RVal::Len { p } => {
                let PlaceL::Whole(path, arr) = self.place(p)? else {
                    return Err(unsupported("the length of a place that is not whole"));
                };
                let Ty::Int { width, .. } = t else {
                    return Err(unsupported("a length that is not an integer"));
                };
                if let Ty::Array {
                    len: c::Len::Lit { n },
                    ..
                } = arr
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
            PlaceL::Split(_, t) | PlaceL::Erased(t) => (t.clone(), None),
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
    fn block(&mut self, mut s: &c::Stmt) -> Result<StmtId> {
        let mut out: Vec<StmtId> = vec![];
        let mut n = 0;
        loop {
            if let Some(rest) = repaired_record(s) {
                (s, n) = (rest, n + 5);
                continue;
            }
            match self.step(s, &mut out) {
                Ok(Some(rest)) => {
                    if self.shared.is_some()
                        && let c::Stmt::Assign { rest: after, .. } = rest
                        && self.empty_repeat(s, rest)
                    {
                        (s, n) = (after.as_ref(), n + 2);
                    } else {
                        (s, n) = (rest, n + 1);
                    }
                }
                Ok(None) => break,
                Err(e) => {
                    let mut e = e.here();
                    e.path[0] += n;
                    return Err(e);
                }
            }
        }
        Ok(self.emit(Stmt::Block(out)))
    }

    /// The `i`th nested chain of a statement.
    fn nested(&mut self, i: usize, s: &c::Stmt) -> Result<StmtId> {
        self.block(s).map_err(|e| e.child(i as u32))
    }

    /// One statement of a chain, its IR appended to `out`: the rest of the
    /// chain, or `None` when the statement ends it.
    fn step<'s>(&mut self, s: &'s c::Stmt, out: &mut Vec<StmtId>) -> Result<Option<&'s c::Stmt>> {
        {
            let start = self.stmts.len();
            let rest: &c::Stmt = match s {
                c::Stmt::Var { x, ty, rest } => {
                    let t = self.close(ty);
                    self.bind_local(x, t)?;
                    rest
                }
                c::Stmt::Assign { p, r, rest } => {
                    self.assign(p, r, out)?;
                    rest
                }
                c::Stmt::OpenAny { .. } => return Err(unsupported("a trait value")),
                // a step: nothing at run time
                c::Stmt::AnyHold { rest, .. }
                | c::Stmt::LetE { rest, .. }
                | c::Stmt::Take { rest, .. }
                | c::Stmt::Put { rest, .. }
                | c::Stmt::Unpack { rest, .. }
                | c::Stmt::Destruct { rest, .. }
                | c::Stmt::Repack { rest, .. } | c::Stmt::Pack { rest, .. }
                | c::Stmt::Select { rest, .. }
                // `clear p` (RFC 0032) ends a plain value: no run-time effect.
                | c::Stmt::Clear { rest, .. } => rest,
                c::Stmt::Release { x, rest, .. } => {
                    self.names.remove(x);
                    rest
                }
                c::Stmt::EndE { x, rest } => {
                    if let Some(Bind::Place(path, _)) = self.names.get(x)
                        && let Some(l) = path.as_local()
                    {
                        let id = self.emit(Stmt::End(l));
                        out.push(id);
                    }
                    rest
                }
                c::Stmt::View {x,p,ty,rest,..} => {
                    let b=self.close(ty);
                    let bind=match self.place(p)? {
                        PlaceL::Whole(path,t)=>{
                            let rt=self.rty(&t)?;
                            let src=self.address_of(path,rt);
                            let rt=self.rty(&b)?;
                            let dest=self.temp(RTy::Ptr(Box::new(rt)));
                            self.emit(Stmt::Assign(Place::local(dest),Value::SlotArray(Operand::Read(src))));
                            Bind::Place(Place::local(dest).deref(),b)
                        }
                        PlaceL::Dyn(l,_)=>Bind::Dyn(l,b),
                        PlaceL::Erased(_)=>Bind::Erased(b),
                        _=>return Err(unsupported("view of a split place"))
                    };
                    self.names.insert(x.clone(),bind);
                    self.flush(start,out);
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
                c::Stmt::Enter { v, f, x, rest, .. } => {
                    let arg = CArg::Shr {
                        p: c::Place::Loc { x: x.clone() },
                    };
                    let r = c::RVal::Call {
                        f: f.clone(),
                        args: vec![arg],
                        largs: vec![],
                        binds: vec![],
                        apart: vec![],
                    };
                    self.assign(&c::Place::Loc { x: v.clone() }, &r, out)?;
                    rest
                }
                c::Stmt::Case { o, arms, .. } => {
                    let id = self.case(o, arms, start, out)?;
                    out.push(id);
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
                    let label = self.label(j);
                    let saved = self.names.clone();
                    let after = self.nested(0, body)?;
                    self.names = saved;
                    let first = self.nested(1, rest)?;
                    let looped = self.emit(Stmt::Loop(label, first));
                    out.push(looped);
                    out.push(after);
                    return Ok(None);
                }
                c::Stmt::Loop { l, body, rest, .. } => {
                    let label = self.label(l);
                    let saved = self.names.clone();
                    let inner = self.nested(0, body)?;
                    self.names = saved;
                    let looped = self.emit(Stmt::Loop(label, inner));
                    out.push(looped);
                    let after = self.nested(1, rest)?;
                    out.push(after);
                    return Ok(None);
                }
                c::Stmt::Jump { j: l, .. } | c::Stmt::Break { l, .. } => {
                    let label = self.find_label(l)?;
                    let id = self.emit(Stmt::Break(label));
                    out.push(id);
                    return Ok(None);
                }
                c::Stmt::Continue { l, .. } => {
                    let label = self.find_label(l)?;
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
                    self.flush(start, out);
                    let id = self.emit(Stmt::Return(o));
                    out.push(id);
                    return Ok(None);
                }
                c::Stmt::RetPlaces { ps, .. } => {
                    self.return_places(ps, out)?;
                    return Ok(None);
                }
                // The permission an abort borrows is logical. An absurd
                // statement is unreachable (its proof of `False`): it runs as
                // an abort would, which no run reaches.
                c::Stmt::Abort { .. } | c::Stmt::Absurd { .. } => {
                    let id = self.emit(Stmt::Abort);
                    out.push(id);
                    return Ok(None);
                }
            };
            Ok(Some(rest))
        }
    }

    fn label(&mut self, name: &str) -> usize {
        let id = self.next_label;
        self.next_label += 1;
        self.labels.insert(name.to_string(), id);
        id
    }

    fn find_label(&self, name: &str) -> Result<usize> {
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
                match &t {
                    Ty::Tuple { elems } => {
                        let rts = elems
                            .iter()
                            .map(|t| self.rty(t))
                            .collect::<Result<Vec<_>>>()?;
                        let parts = rts
                            .iter()
                            .enumerate()
                            .map(|(i, rt)| {
                                rt.is_runtime().then(|| {
                                    path.clone().then(Proj::Field(runtime_position(&rts, i)))
                                })
                            })
                            .collect();
                        Bind::Split(parts, t)
                    }
                    _ => Bind::Place(path, t),
                }
            }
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

    /// Lower only the sealed library accessors. The permissions and
    /// snapshot equations are erased. With one cell only the pointer
    /// survives. A slice also keeps the element offsets and length.
    fn storage_slot(
        &mut self,
        x: &str,
        f: &c::Target,
        args: &[CArg],
        out: &mut Vec<StmtId>,
    ) -> Result<bool> {
        let Callee::Fn { g } = &f.callee else {
            return Ok(false);
        };
        let (exclusive, range) = match g.as_str() {
            "std::mem::storage_ref" => (false, false),
            "std::mem::storage_mut" => (true, false),
            "std::mem::storage_slice" => (false, true),
            "std::mem::storage_slice_mut" => (true, true),
            _ => return Ok(false),
        };
        let Some((_, _, sig)) = self.target(f)? else {
            return Err(unsupported("missing storage accessor"));
        };
        let FnResult::Places { components } = &sig.ret else {
            return Err(unsupported("a storage accessor returning a value"));
        };
        let ([(_, (CMode::Val, Ty::Ptr { target })), rest @ ..], [(mode, result)]) =
            (sig.params.as_slice(), components.as_slice())
        else {
            return Err(unsupported("invalid storage accessor signature"));
        };
        let slot = match (result, range) {
            (Ty::Slice { elem }, true) => elem.as_ref(),
            (t, false) => t,
            _ => return Err(unsupported("a storage slice without a slice result")),
        };
        if self.cx.bodies.contains_key(g.as_str())
            || *mode != exclusive
            || !matches!(slot, Ty::Named { name, args: types, .. }
              if name == "std::partial::Slot" && matches!(types.as_slice(), [t] if t == target.as_ref()))
        {
            return Err(unsupported(
                "storage accessor does not lend its pointer's slot",
            ));
        }
        let start = self.stmts.len();
        let [CArg::Val { o }, indices @ ..] = args else {
            return Err(unsupported("a storage accessor without a pointer"));
        };
        let Some(base) = self.operand(o)? else {
            return Err(unsupported("an erased storage address"));
        };
        let slot_type = self.rty(slot)?;
        let ptr = self.temp(RTy::Ptr(Box::new(slot_type)));
        self.emit(Stmt::Assign(Place::local(ptr), Value::StorageSlot(base)));
        let place = match (range, rest, indices) {
            (false, [], []) => Place::local(ptr).deref(),
            (
                true,
                [(_, (CMode::Val, a)), (_, (CMode::Val, b))],
                [CArg::Val { o: lo }, CArg::Val { o: hi }],
            ) if a == b && self.rty(a)? == self.cx.usize_rty() => {
                let lo = self.index(lo)?;
                let hi = self.index(hi)?;
                let slice = self.rty(result)?;
                let local = Place::local(self.temp(slice));
                self.emit(Stmt::Assign(
                    local.clone(),
                    Value::Range(Place::local(ptr), lo, hi),
                ));
                local
            }
            _ => return Err(unsupported("invalid storage range indices")),
        };
        self.flush(start, out);
        self.names
            .insert(x.to_string(), Bind::Place(place, result.clone()));
        Ok(true)
    }

    /// `hold x = f(..)`: the accessor returns a pointer per yielded place.
    fn hold_call(
        &mut self,
        x: &str,
        f: &c::Target,
        args: &[CArg],
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        if self.storage_slot(x, f, args, out)? || self.hold_shared(x, f, args, out)? {
            return Ok(());
        }
        let start = self.stmts.len();
        let Some((id, sig)) = self.resolve(f)? else {
            return Err(unsupported("an erased accessor"));
        };
        let FnResult::Places { components } = &sig.ret else {
            return Err(unsupported("a hold of a call that yields no place"));
        };
        let args = self.args(&sig.params, args)?;
        let rt = result_rty(self.cx, &sig.ret)?;
        let tmp = self.temp(rt);
        self.emit(Stmt::Assign(Place::local(tmp), Value::Call(id, args)));
        self.flush(start, out);
        let bind = match components.as_slice() {
            [(_, t)] => Bind::Place(loan_place(Place::local(tmp), t), t.clone()),
            _ => {
                let mut parts = vec![];
                let mut i = 0;
                for (_, t) in components {
                    if self.rty(t)?.is_runtime() {
                        parts.push(Some(loan_place(Place::local(tmp).then(Proj::Field(i)), t)));
                        i += 1;
                    } else {
                        parts.push(None);
                    }
                }
                Bind::Split(
                    parts,
                    Ty::Tuple {
                        elems: components.iter().map(|c| c.1.clone()).collect(),
                    },
                )
            }
        };
        self.names.insert(x.to_string(), bind);
        Ok(())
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
                    let tmp = self.temp(loan_repr(rt));
                    let value = if descriptor(&t) {
                        Value::Use(Operand::Read(path))
                    } else {
                        Value::Address(path)
                    };
                    self.emit(Stmt::Assign(Place::local(tmp), value));
                    addrs.push((tmp, self.locals[tmp.0].ty));
                }
                PlaceL::Erased(_) => {}
                // A dynamic place in a shared body: its address, as bytes.
                PlaceL::Dyn(l, _) => addrs.push((l, self.locals[l.0].ty)),
                _ => return Err(unsupported("yielding a split place or a payload")),
            }
        }
        let o = match addrs.as_slice() {
            [(one, _)] => Operand::Read(Place::local(*one)),
            _ => {
                let rt = RTy::Tuple(
                    addrs
                        .iter()
                        .map(|(_, ty)| self.types[ty.0].clone())
                        .collect(),
                );
                let sid = self.type_id(rt.clone()).0;
                let tmp = self.temp(rt);
                let ops = addrs
                    .iter()
                    .map(|(a, _)| Operand::Read(Place::local(*a)))
                    .collect();
                self.emit(Stmt::Assign(Place::local(tmp), Value::Struct(sid, ops)));
                Operand::Read(Place::local(tmp))
            }
        };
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
        // Shared generic bodies locate the payload with the dictionary's
        // dynamic layout. The field move below handles both representations.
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
                PlaceL::Whole(_, t) | PlaceL::Erased(t) | PlaceL::Split(_, t) => t,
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
            for (x, ft) in binds.iter().flatten().zip(&variants[vi].1) {
                locals.extend(self.bind_local(x, ft.clone())?);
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
    types: Vec<Ty>,
) -> Result<(String, Vec<Ty>)> {
    let (recv, rest) = args
        .split_first()
        .ok_or_else(|| unsupported("a member call with no receiver"))?;
    let (i, s) = cx
        .impl_at(recv, r#trait, rest)
        .ok_or_else(|| unsupported("a member call with no implementation"))?;
    if let Some(g) = c::kernel::lookup(&i.members, m) {
        let mut all = i
            .type_params
            .iter()
            .map(|q| c::kernel::lookup(&s, q.name.as_str()).cloned())
            .collect::<Option<Vec<Ty>>>()
            .ok_or_else(|| unsupported("an implementation parameter its head does not fix"))?;
        all.extend(types);
        return Ok((g.clone(), all));
    }
    let decl = trait_decl(cx, r#trait)?;
    let g = c::kernel::lookup(&decl.defaults, m)
        .ok_or_else(|| unsupported("a member its implementation does not name"))?;
    let mut all = args.to_vec();
    all.extend(types);
    Ok((g.clone(), all))
}

pub(crate) fn close_sig(cx: &Cx<'_>, sig: &c::FnSig, s: &Subst) -> c::FnSig {
    close_sig_in(cx, sig, s, &[])
}

/// [`close_sig`] under the type parameters `scope` ([`Cx::close_in`]).
pub(crate) fn close_sig_in(
    cx: &Cx<'_>,
    sig: &c::FnSig,
    s: &Subst,
    scope: &[c::TyParam],
) -> c::FnSig {
    let mut out = sig.clone();
    for p in &mut out.params {
        p.1.1 = cx.close_in(&p.1.1, s, scope);
    }
    out.ret = match &sig.ret {
        FnResult::Owned { ty } => FnResult::Owned {
            ty: cx.close_in(ty, s, scope),
        },
        FnResult::Places { components } => FnResult::Places {
            components: components
                .iter()
                .map(|(m, t)| (*m, cx.close_in(t, s, scope)))
                .collect(),
        },
    };
    out
}

/// The runtime result of a function: its value, or a pointer per yielded
/// place (a tuple of them for more than one).
// A slice place includes its length. A range expression builds a fresh
// descriptor in the callee, so returning its address would leave a
// dangling pointer. Return the two words by value, keeping the loan on
// the original elements. Sized places still return their address.
fn descriptor(t: &Ty) -> bool {
    matches!(t, Ty::Slice { .. } | Ty::Str)
}

fn loan_repr(rt: RTy) -> RTy {
    match rt {
        RTy::Slice(_) | RTy::Str => rt,
        _ => RTy::Ptr(Box::new(rt)),
    }
}

fn loan_place(p: Place, ty: &Ty) -> Place {
    if descriptor(ty) { p } else { p.deref() }
}

pub(crate) fn result_rty(cx: &Cx<'_>, r: &FnResult) -> Result<RTy> {
    Ok(match r {
        FnResult::Owned { ty } => match cx.rty(ty)? {
            RTy::Erased => RTy::unit(),
            t => t,
        },
        FnResult::Places { components } => {
            let mut ptrs = vec![];
            for (_, t) in components {
                let rt = cx.rty(t)?;
                if rt.is_runtime() {
                    ptrs.push(loan_repr(rt));
                }
            }
            match ptrs.len() {
                1 => ptrs.pop().unwrap(),
                _ => RTy::Tuple(ptrs),
            }
        }
    })
}

impl<'a, 'p> Fx<'a, 'p> {
    fn new(cx: &'a Cx<'p>, s: Subst) -> Self {
        Fx {
            cx,
            s,
            locals: vec![],
            stmts: vec![],
            types: vec![],
            type_ids: FxMap::default(),
            callees: vec![],
            callee_ids: FxMap::default(),
            names: FxMap::default(),
            labels: FxMap::default(),
            next_label: 0,
            shared: None,
            scope: vec![],
            tables: vec![],
        }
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
            (CMode::Shr | CMode::Mut, Ty::Tuple { elems }) => {
                let mut parts = vec![];
                for (i, et) in elems.iter().enumerate() {
                    let ert = self.rty(et)?;
                    if ert.is_runtime() {
                        let local = self.new_local(&format!("{x}.{i}"), ert);
                        params.push(Param {
                            local,
                            mode: ir_mode,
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
                });
                self.names
                    .insert(x.to_string(), Bind::Place(Place::local(local), t.clone()));
            }
        }
        Ok(())
    }

    /// The lowered function.
    fn finish(
        self,
        name: String,
        linkage: crate::Linkage,
        params: Vec<Param>,
        result: TypeId,
        body: Option<StmtId>,
    ) -> Lowered {
        Lowered {
            function: Function {
                name,
                linkage,
                params,
                result,
                locals: self.locals,
                body,
                statements: self.stmts,
            },
            types: self.types,
            callees: self.callees,
            tables: self.tables,
        }
    }
}

/// The name of a function at type arguments.
pub(crate) fn instance_name(inst: &Instance) -> String {
    if inst.key.1.is_empty() {
        inst.name.clone()
    } else {
        let args: Vec<String> = inst.key.1.iter().map(|t| t.to_string()).collect();
        format!("{}<{}>", inst.name, args.join(", "))
    }
}

/// Lower one instance: the work item. `shared` says to compile a generic
/// function at its type arguments as an adapter to its shared body.
pub(crate) fn lower(cx: &Cx<'_>, inst: &Instance, shared: bool) -> Result<Lowered> {
    match &inst.kind {
        Kind::Shared => return shared::lower_shared(cx, inst),
        Kind::Thunk { r#trait, member } => return shared::lower_thunk(cx, inst, r#trait, *member),
        Kind::Glue => return lower_glue(cx, inst),
        Kind::RecordDrop => return lower_record_drop(cx, inst),
        Kind::SharedGlue => return shared::lower_shared_glue(cx, inst),
        Kind::Instance if shared && !inst.types.is_empty() => {
            return shared::lower_adapter(cx, inst);
        }
        Kind::Instance => {}
    }
    let sig = cx
        .fns
        .get(inst.name.as_str())
        .copied()
        .ok_or_else(|| unsupported("a call of a function the program does not declare"))?;
    let s = bind(&sig.type_params, &inst.types)?;
    let closed = close_sig(cx, sig, &s);
    let mut fx = Fx::new(cx, s);
    let mut params = vec![];
    for (x, (mode, t)) in &closed.params {
        fx.param(x, *mode, t, &mut params)?;
    }
    let result_rt = result_rty(cx, &closed.ret)?;
    let result = fx.type_id(result_rt);
    let body = match cx.bodies.get(inst.name.as_str()) {
        Some(b) => Some(fx.block(b)?),
        None => None,
    };
    let linkage = if sig.c_abi {
        crate::Linkage::C
    } else {
        crate::Linkage::Internal
    };
    Ok(fx.finish(instance_name(inst), linkage, params, result, body))
}

/// The drop glue of a concrete type: `fn(x: &mut T)`, its body
/// [`Fx::glue_body`] followed by a return.
fn lower_glue(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let [t] = inst.types.as_slice() else {
        return Err(unsupported("drop glue of other than one type"));
    };
    let mut fx = Fx::new(cx, vec![]);
    let rt = fx.rty(t)?;
    let x = fx.new_local("x", rt);
    let params = vec![Param {
        local: x,
        mode: super::link::mode(CMode::Mut),
    }];
    let result = fx.type_id(RTy::Tuple(vec![]));
    let work = fx.glue_body(Place::local(x), t)?;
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
        })
        .collect();
    let result = fx.type_id(RTy::Tuple(vec![]));
    if let [t] = inst.types.as_slice() {
        let rt = fx.rty(t)?;
        let p = fx.typed_pointer(x, rt);
        let glue = fx.glue(t)?;
        let u = fx.temp(RTy::Tuple(vec![]));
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

#[cfg(test)]
mod tests {
    use super::{c, repaired_record};
    use c::Stmt::{Assign, Clear, EndE, Ret, Var};
    use proverb_store::terms::Store;

    #[test]
    fn proof_only_repair_requires_the_exact_fields_and_temporary() {
        let mut store = Store::new();
        let proof = c::terms::mk::var(&mut store, "evidence");
        let local = |x: &str| c::Place::Loc { x: x.into() };
        let field = |x: &str, f: &str| c::Place::Field {
            p: Box::new(local(x)),
            f: f.into(),
        };
        let temp_ty = c::Ty::Named {
            name: "Pair".into(),
            args: vec![],
            indices: vec![],
        };
        let reconstruction = |root, first, second, last: &str| {
            let tail = Ret {
                o: c::Operand::Const { c: c::Const::Unit },
                gives: vec![],
            };
            let end = EndE {
                x: last.into(),
                rest: Box::new(tail),
            };
            let put = Assign {
                p: local("a"),
                r: c::RVal::Use {
                    o: c::Operand::Move { p: local("tmp") },
                },
                rest: Box::new(end),
            };
            let clear = Clear {
                p: local("a"),
                rest: Box::new(put),
            };
            let pack = Assign {
                p: local("tmp"),
                r: c::RVal::Struct {
                    ty: temp_ty.clone(),
                    fields: vec![
                        (
                            "x".into(),
                            c::Operand::Copy {
                                p: field(root, first),
                            },
                        ),
                        (
                            "y".into(),
                            c::Operand::Move {
                                p: field(root, second),
                            },
                        ),
                    ],
                    logical: vec![("invariant".into(), proof)],
                },
                rest: Box::new(clear),
            };
            Var {
                x: "tmp".into(),
                ty: temp_ty.clone(),
                rest: Box::new(pack),
            }
        };
        let good = reconstruction("a", "x", "y", "tmp");
        assert!(matches!(repaired_record(&good), Some(Ret { .. })));
        for bad in [
            reconstruction("a", "y", "x", "tmp"),
            reconstruction("b", "x", "y", "tmp"),
            reconstruction("a", "x", "y", "a"),
        ] {
            assert!(repaired_record(&bad).is_none());
        }
    }
}
