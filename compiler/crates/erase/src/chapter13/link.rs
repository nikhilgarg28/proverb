//! The instances of a program, lowered in rounds and linked into one IR
//! program.
//!
//! Round 0 lowers the roots, the functions with no type parameters, in
//! declaration order. Each later round lowers the instances the previous
//! round asked for and no earlier round had, in the order they were first
//! asked for. Lowering is a pure function of the program and one instance,
//! so a round runs its items on any number of threads; asking and linking
//! run on one, in that fixed order.

use proverb_core::chapter13::{self as c, Ty};
use proverb_core::intern::FxMap;

use super::body::{Lowered, constant, lower, thunk_abi};
use super::ty::RTy;
use super::{
    Compile, Cx, Instance, Kind, RECORD_DROP, RECORD_DROP_NONE, Specialization, Table,
    runtime_members, trait_decl, unsupported,
};
use crate::ir::*;
use crate::{IntegerValue, Result, map_items};

pub(super) fn lower_one(cx: &Cx<'_>, policy: Specialization, inst: &Instance) -> Result<Lowered> {
    let shared = !inst.types.is_empty()
        && inst.kind == Kind::Instance
        && policy.compile(cx, &inst.name) == Compile::Shared;
    let item = lower(cx, inst, shared).map_err(|mut e| {
        e.function = Some(inst.name.clone());
        e
    })?;
    if item
        .callees
        .iter()
        .any(|callee| callee.types.iter().any(|t| ty_depth(t) > INSTANCE_DEPTH))
    {
        return Err(unbounded(&inst.name));
    }
    Ok(item)
}

pub(crate) fn link(cx: &Cx<'_>, policy: Specialization, threads: usize) -> Result<Program> {
    let mut instances: Vec<Instance> = vec![];
    let mut ids: FxMap<(String, Vec<RTy>), usize> = FxMap::default();
    for (name, sig) in &cx.p.fns {
        if sig.erased || sig.intrinsic.is_some() || !sig.type_params.is_empty() {
            continue;
        }
        let key = (name.clone(), vec![]);
        if ids.insert(key.clone(), instances.len()).is_some() {
            return Err(unsupported("two functions of one name"));
        }
        instances.push(Instance {
            name: name.clone(),
            types: vec![],
            key,
            kind: Kind::Instance,
        });
    }
    let mut lowered: Vec<(Lowered, Vec<usize>, Vec<usize>)> = vec![];
    // The member tables: (trait, runtime type), the type, the thunk of each
    // runtime member.
    let mut tables: Vec<((Table, RTy), Ty, Vec<usize>)> = vec![];
    let mut next = 0;
    while next < instances.len() {
        let end = instances.len();
        let round = map_items(end - next, threads, |i| {
            lower_one(cx, policy, &instances[next + i])
        });
        for l in round {
            let l = l?;
            let mut map = vec![];
            for inst in &l.callees {
                let id = *ids.entry(inst.key.clone()).or_insert_with(|| {
                    instances.push(inst.clone());
                    instances.len() - 1
                });
                map.push(id);
            }
            let mut table_map = vec![];
            for (table, t) in &l.tables {
                let key = (table.clone(), cx.rty(t)?);
                let k = match tables.iter().position(|(k, _, _)| *k == key) {
                    Some(k) => k,
                    None => {
                        let mut entries = vec![];
                        let bound = match table {
                            Table::Members(b) => b,
                            Table::Record => {
                                let inst = record_drop(cx, t, &key.1);
                                let id = *ids.entry(inst.key.clone()).or_insert_with(|| {
                                    instances.push(inst);
                                    instances.len() - 1
                                });
                                tables.push((key, t.clone(), vec![id]));
                                table_map.push(tables.len() - 1);
                                continue;
                            }
                        };
                        let r#trait = &bound.r#trait;
                        // The receiver, then the trait's arguments.
                        let types: Vec<Ty> = std::iter::once(t.clone())
                            .chain(bound.args.iter().cloned())
                            .collect();
                        for (m, (name, _)) in runtime_members(cx, r#trait)?.into_iter().enumerate()
                        {
                            let inst = Instance {
                                name: format!("{}.{name}", c::print::bound(cx.st, bound)),
                                types: types.clone(),
                                key: (
                                    format!("{}.{name}<thunk>", c::print::bound(cx.st, bound)),
                                    vec![key.1.clone()],
                                ),
                                kind: Kind::Thunk {
                                    r#trait: r#trait.clone(),
                                    member: m,
                                },
                            };
                            let id = *ids.entry(inst.key.clone()).or_insert_with(|| {
                                instances.push(inst);
                                instances.len() - 1
                            });
                            entries.push(id);
                        }
                        // The drop entry of each associated type's record.
                        for a in &trait_decl(cx, r#trait)?.assocs {
                            let at = assoc_at(cx, bound, t, a);
                            let inst = record_drop(cx, &at, &cx.rty(&at)?);
                            let id = *ids.entry(inst.key.clone()).or_insert_with(|| {
                                instances.push(inst);
                                instances.len() - 1
                            });
                            entries.push(id);
                        }
                        tables.push((key, t.clone(), entries));
                        tables.len() - 1
                    }
                };
                table_map.push(k);
            }
            lowered.push((l, map, table_map));
        }
        next = end;
    }
    let mut types = Types::new(cx);
    for (l, callees, table_map) in lowered {
        let f = types.function(l, &callees, &table_map)?;
        types.program.functions.push(f);
    }
    for s in &cx.statics {
        let ty = types.runtime(&s.storage)?;
        let init = match &s.decl.init {
            c::Const::Str { value } => value
                .bytes()
                .map(|b| Operand::Integer {
                    bits: 8,
                    signed: false,
                    value: IntegerValue::Unsigned(u128::from(b)),
                })
                .collect(),
            other => vec![constant(other)?],
        };
        types.program.statics.push(Static {
            name: s.decl.name.clone(),
            ty,
            init,
        });
    }
    for ((table, rt), t, entries) in &tables {
        let bound = match table {
            Table::Members(b) => b,
            Table::Record => {
                // `{ size, align, drop }` (`RTy::Record(0)`).
                let ty = types.runtime(&RTy::Record(0))?;
                let (size, align) = match types.id(rt)? {
                    Some(id) => (Operand::SizeOf(id), Operand::AlignOf(id)),
                    None => (cx.usize_const(0), cx.usize_const(1)),
                };
                types.program.statics.push(Static {
                    name: format!("record for {rt}"),
                    ty,
                    init: vec![size, align, Operand::Function(entries[0])],
                });
                continue;
            }
        };
        let r#trait = &bound.r#trait;
        let ty = types.runtime(&RTy::Table(r#trait.clone()))?;
        let assocs = &trait_decl(cx, r#trait)?.assocs;
        let members = entries.len() - assocs.len();
        let mut init: Vec<Operand> = entries[..members]
            .iter()
            .map(|&f| Operand::Function(f))
            .collect();
        for (a, &drop) in assocs.iter().zip(&entries[members..]) {
            let at = assoc_at(cx, bound, t, a);
            let (size, align) = match types.id(&cx.rty(&at)?)? {
                Some(id) => (Operand::SizeOf(id), Operand::AlignOf(id)),
                None => (cx.usize_const(0), cx.usize_const(1)),
            };
            init.push(size);
            init.push(align);
            init.push(Operand::Function(drop));
        }
        types.program.statics.push(Static {
            name: format!("{} table for {rt}", c::print::bound(cx.st, bound)),
            ty,
            init,
        });
    }
    Ok(types.program)
}

/// The drop entry of the record of the concrete type `t`, of runtime type
/// `rt`: its drop glue, or the entry that does nothing when `t` has no
/// cleanup.
fn record_drop(cx: &Cx<'_>, t: &Ty, rt: &RTy) -> Instance {
    if rt.is_runtime() && !cx.classes().plain(t) {
        Instance {
            name: RECORD_DROP.to_string(),
            types: vec![t.clone()],
            key: (RECORD_DROP.to_string(), vec![rt.clone()]),
            kind: Kind::RecordDrop,
        }
    } else {
        Instance {
            name: RECORD_DROP_NONE.to_string(),
            types: vec![],
            key: (RECORD_DROP_NONE.to_string(), vec![]),
            kind: Kind::RecordDrop,
        }
    }
}

/// The associated type `a` of the trait of `b`, at its arguments, at the
/// concrete type `t`.
fn assoc_at(cx: &Cx<'_>, b: &c::Bound, t: &Ty, a: &str) -> Ty {
    cx.close(
        &Ty::Assoc {
            r#trait: b.r#trait.clone(),
            args: std::iter::once(t.clone())
                .chain(b.args.iter().cloned())
                .collect(),
            name: a.to_string(),
            indices: vec![],
        },
        &vec![],
    )
}

/// The program's types, interned in the order they are first met.
struct Types<'a, 'p> {
    cx: &'a Cx<'p>,
    program: Program,
    ids: FxMap<RTy, TypeId>,
    nodes: FxMap<Type, TypeId>,
}

/// A core type for a runtime type: what is needed to lay it out.
fn to_ty(t: &RTy) -> Ty {
    let all = |ts: &[RTy]| ts.iter().map(to_ty).collect();
    match t {
        RTy::Int { bits, signed } => Ty::Int {
            width: *bits,
            signed: *signed,
            size: false,
        },
        RTy::Size { bits, signed } => Ty::Int {
            width: *bits,
            signed: *signed,
            size: true,
        },
        RTy::Bool => Ty::Bool,
        RTy::Char => Ty::Char,
        RTy::Float(w) => Ty::Float { width: *w },
        RTy::Ptr(t) => Ty::Ptr {
            target: Box::new(to_ty(t)),
        },
        RTy::Array(t, n) => Ty::Array {
            elem: Box::new(to_ty(t)),
            len: c::Len::Lit { n: *n },
        },
        RTy::Slice(t) => Ty::Slice {
            elem: Box::new(to_ty(t)),
        },
        RTy::Str => Ty::Str,
        RTy::Tuple(ts) => Ty::Tuple { elems: all(ts) },
        RTy::Named { name, args } => Ty::Named {
            name: name.clone(),
            args: all(args),
            indices: vec![],
        },
        RTy::FnPtr(ps, r) => Ty::FnPtr {
            modes: ps
                .iter()
                .map(|p| match p.0 {
                    Mode::Value => c::Mode::Val,
                    Mode::Shared => c::Mode::Shr,
                    Mode::Mutable => c::Mode::Mut,
                })
                .collect(),
            params: ps.iter().map(|p| to_ty(&p.1)).collect(),
            ret: Box::new(to_ty(r)),
        },
        RTy::Never => Ty::Never,
        RTy::Erased => Ty::Logical {
            ty: c::LogicalTy::None,
        },
        RTy::Table(_) | RTy::Record(_) => {
            unreachable!("a member table or a record is no type argument")
        }
    }
}

impl<'a, 'p> Types<'a, 'p> {
    fn new(cx: &'a Cx<'p>) -> Self {
        let mut t = Types {
            cx,
            program: Program {
                target: Some(cx.target),
                ..Program::default()
            },
            ids: FxMap::default(),
            nodes: FxMap::default(),
        };
        // The scalar types every backend may name, in a fixed order.
        t.node(Type::U32);
        t.node(Type::Bool);
        t.node(Type::Unit);
        t.node(Type::Char);
        for bits in [8, 16, 32, 64] {
            for signed in [false, true] {
                if bits != 32 || signed {
                    t.node(Type::Integer { bits, signed });
                }
            }
        }
        t
    }

    fn node(&mut self, ty: Type) -> TypeId {
        if let Some(id) = self.nodes.get(&ty) {
            return *id;
        }
        let id = TypeId(self.program.types.len());
        self.program.types.push(ty.clone());
        self.nodes.insert(ty, id);
        id
    }

    fn runtime(&mut self, t: &RTy) -> Result<TypeId> {
        self.id(t)?
            .ok_or_else(|| unsupported("a logical type where a value is needed"))
    }

    /// The IR type of a runtime type; none for a logical one.
    fn id(&mut self, t: &RTy) -> Result<Option<TypeId>> {
        if let Some(id) = self.ids.get(t) {
            return Ok(Some(*id));
        }
        let node = match t {
            RTy::Erased => return Ok(None),
            RTy::Size { bits, signed } => {
                return self.id(&RTy::Int {
                    bits: *bits,
                    signed: *signed,
                });
            }
            RTy::Int {
                bits: 32,
                signed: false,
            } => Type::U32,
            RTy::Int { bits, signed } => Type::Integer {
                bits: *bits,
                signed: *signed,
            },
            RTy::Bool => Type::Bool,
            RTy::Char => Type::Char,
            RTy::Float(w) => Type::Float(*w),
            RTy::Never => Type::Unit,
            RTy::Tuple(ts) if ts.is_empty() => Type::Unit,
            RTy::Ptr(e) => Type::Pointer(self.runtime(e)?),
            RTy::Array(e, n) => Type::Array(self.runtime(e)?, *n),
            RTy::Slice(e) => Type::Slice(self.runtime(e)?),
            RTy::Str => Type::Slice(self.node(Type::Integer {
                bits: 8,
                signed: false,
            })),
            RTy::FnPtr(ps, r) => {
                let mut params = vec![];
                for (m, p) in ps {
                    match (m, p) {
                        (Mode::Value, p) => {
                            if let Some(id) = self.id(p)? {
                                params.push((Mode::Value, id));
                            }
                        }
                        (m, RTy::Tuple(es)) => {
                            for e in es {
                                if let Some(id) = self.id(e)? {
                                    params.push((*m, id));
                                }
                            }
                        }
                        (m, p) => {
                            if let Some(id) = self.id(p)? {
                                params.push((*m, id));
                            }
                        }
                    }
                }
                let ret = match self.id(r)? {
                    Some(id) => id,
                    None => self.node(Type::Unit),
                };
                Type::FnPtr(params, ret)
            }
            RTy::Tuple(ts) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.program.structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    copy: false,
                    discard: false,
                    has_erased_fields: false,
                    fields: vec![],
                });
                let mut fields = vec![];
                for (i, e) in ts.iter().enumerate() {
                    if let Some(ty) = self.id(e)? {
                        fields.push(Field {
                            name: i.to_string(),
                            ty,
                        });
                    }
                }
                let d = &mut self.program.structs[s];
                d.has_erased_fields = fields.len() != ts.len();
                d.fields = fields;
                return Ok(Some(id));
            }
            RTy::Record(n) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.program.structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    copy: true,
                    discard: true,
                    has_erased_fields: false,
                    fields: vec![],
                });
                let word = self.runtime(&self.cx.usize_rty())?;
                let bp = super::body::byte_ptr();
                let drop = self.runtime(&RTy::FnPtr(
                    vec![
                        (crate::Mode::Value, bp.clone()),
                        (crate::Mode::Value, bp.clone()),
                    ],
                    Box::new(RTy::unit()),
                ))?;
                let mut fields = vec![
                    Field {
                        name: "size".into(),
                        ty: word,
                    },
                    Field {
                        name: "align".into(),
                        ty: word,
                    },
                    Field {
                        name: "drop".into(),
                        ty: drop,
                    },
                ];
                if *n > 0 {
                    fields.push(Field {
                        name: "args".into(),
                        ty: self.runtime(&RTy::Array(Box::new(bp), *n as u64))?,
                    });
                }
                self.program.structs[s].fields = fields;
                return Ok(Some(id));
            }
            RTy::Table(r#trait) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.program.structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    copy: true,
                    discard: true,
                    has_erased_fields: false,
                    fields: vec![],
                });
                let mut fields = vec![];
                for (i, (_, sig)) in runtime_members(self.cx, r#trait)?.into_iter().enumerate() {
                    let ty = self.runtime(&thunk_abi(self.cx, sig)?)?;
                    fields.push(Field {
                        name: i.to_string(),
                        ty,
                    });
                }
                let word = self.runtime(&self.cx.usize_rty())?;
                let bp = super::body::byte_ptr();
                let drop = self.runtime(&RTy::FnPtr(
                    vec![(crate::Mode::Value, bp.clone()), (crate::Mode::Value, bp)],
                    Box::new(RTy::unit()),
                ))?;
                for a in &trait_decl(self.cx, r#trait)?.assocs {
                    for (w, ty) in [("size", word), ("align", word), ("drop", drop)] {
                        fields.push(Field {
                            name: format!("{a}.{w}"),
                            ty,
                        });
                    }
                }
                self.program.structs[s].fields = fields;
                return Ok(Some(id));
            }
            RTy::Named { name, .. } => {
                let ty = to_ty(t);
                if let Some(decl) = self.cx.structs.get(name.as_str()) {
                    let s = self.program.structs.len();
                    let id = self.reserve(t, Type::Struct(s));
                    self.program.structs.push(Struct {
                        name: t.to_string(),
                        linkage: crate::Linkage::Internal,
                        copy: decl.copy,
                        discard: decl.plain,
                        has_erased_fields: false,
                        fields: vec![],
                    });
                    let decl_fields = self.cx.struct_fields(&ty)?;
                    let mut fields = vec![];
                    for (f, ft) in &decl_fields {
                        let rt = self.cx.rty(ft)?;
                        if let Some(ty) = self.id(&rt)? {
                            fields.push(Field {
                                name: f.clone(),
                                ty,
                            });
                        }
                    }
                    let d = &mut self.program.structs[s];
                    d.has_erased_fields = fields.len() != decl_fields.len();
                    d.fields = fields;
                    return Ok(Some(id));
                }
                let e = self.program.enums.len();
                let id = self.reserve(t, Type::Enum(e));
                let untagged = self.cx.enums.get(name.as_str()).is_some_and(|d| d.union);
                self.program.enums.push(Enum {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    variants: vec![],
                    untagged,
                });
                let mut variants = vec![];
                for (v, payload) in self.cx.enum_variants(&ty)? {
                    let mut fields = vec![];
                    for ft in &payload {
                        let rt = self.cx.rty(ft)?;
                        fields.extend(self.id(&rt)?);
                    }
                    variants.push(Variant { name: v, fields });
                }
                self.program.enums[e].variants = variants;
                return Ok(Some(id));
            }
        };
        let id = self.node(node);
        self.ids.insert(t.clone(), id);
        Ok(Some(id))
    }

    /// Give a struct or enum its type before its fields, which may point
    /// back to it.
    fn reserve(&mut self, t: &RTy, node: Type) -> TypeId {
        let id = self.node(node);
        self.ids.insert(t.clone(), id);
        id
    }

    /// The struct index of a type a function names in a `Value::Struct`.
    fn struct_index(&mut self, t: &RTy) -> Result<usize> {
        let id = self.runtime(t)?;
        match self.program.types[id.0] {
            Type::Struct(s) => Ok(s),
            _ => Err(unsupported("a struct value of a type that is not a struct")),
        }
    }

    fn enum_index(&mut self, t: &RTy) -> Result<usize> {
        let id = self.runtime(t)?;
        match self.program.types[id.0] {
            Type::Enum(e) => Ok(e),
            _ => Err(unsupported("a variant of a type that is not an enum")),
        }
    }

    /// The lowered function with its own type and callee indices replaced
    /// by the program's.
    fn function(&mut self, l: Lowered, callees: &[usize], tables: &[usize]) -> Result<Function> {
        use super::body::Data;
        let data: Vec<_> = l
            .data
            .iter()
            .map(|item| match item {
                Data::Static(name) => self.cx.static_ids[name.as_str()],
                Data::Table(k) => self.cx.statics.len() + tables[*k],
            })
            .collect();
        let place = |p: &mut Place| {
            if let Root::Static(i) = &mut p.root {
                *i = data[*i];
            }
        };
        let mut types = vec![];
        for t in &l.types {
            types.push(self.id(t)?);
        }
        let ty = |id: TypeId| -> Result<TypeId> {
            types[id.0].ok_or_else(|| unsupported("a logical type where a value is needed"))
        };
        let mut f = l.function;
        f.result = ty(f.result)?;
        for local in &mut f.locals {
            local.ty = ty(local.ty)?;
        }
        let operand = |o: &mut Operand| -> Result<()> {
            match o {
                Operand::Function(i) => *i = callees[*i],
                Operand::Read(p) => place(p),
                Operand::SizeOf(t) | Operand::AlignOf(t) => *t = ty(*t)?,
                _ => {}
            }
            Ok(())
        };
        for s in &mut f.statements {
            match s {
                Stmt::Assign(dest, v) => {
                    place(dest);
                    match v {
                        Value::Use(o)
                        | Value::CharConversion(o)
                        | Value::FloatBitConversion(o)
                        | Value::ArrayRepeat(o)
                        | Value::Not(o)
                        | Value::Count(_, o)
                        | Value::Neg(_, o) => operand(o)?,
                        Value::Convert(_, o, t) => {
                            operand(o)?;
                            *t = ty(*t)?;
                        }
                        Value::Prim(_, _, a, b) => {
                            operand(a)?;
                            operand(b)?;
                        }
                        Value::Call(g, args) => {
                            *g = callees[*g];
                            for a in args {
                                match a {
                                    Arg::Value(o) => operand(o)?,
                                    Arg::Shared(p) | Arg::Mutable(p) => place(p),
                                }
                            }
                        }
                        Value::CallPtr(o, args) => {
                            operand(o)?;
                            for a in args {
                                match a {
                                    Arg::Value(o) => operand(o)?,
                                    Arg::Shared(p) | Arg::Mutable(p) => place(p),
                                }
                            }
                        }
                        Value::Struct(sid, os) => {
                            *sid = self.struct_index(&l.types[*sid])?;
                            os.iter_mut().try_for_each(operand)?;
                        }
                        Value::Enum(eid, _, os) => {
                            *eid = self.enum_index(&l.types[*eid])?;
                            os.iter_mut().try_for_each(operand)?;
                        }
                        Value::Array(os) => os.iter_mut().try_for_each(operand)?,
                        Value::PointerCast(o, t) => {
                            operand(o)?;
                            *t = ty(*t)?;
                        }
                        Value::Offset(a, b) | Value::Slot(a, b) => {
                            operand(a)?;
                            operand(b)?;
                        }
                        Value::Address(p) | Value::Range(p, ..) | Value::Len(p, ..) => place(p),
                        Value::SlotMark | Value::Load(_) => {}
                    }
                }
                Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => place(p),
                Stmt::If(o, ..)
                | Stmt::Case(o, _)
                | Stmt::Return(o)
                | Stmt::Assert(o)
                | Stmt::SlotRelease(o)
                | Stmt::Store(_, o) => operand(o)?,
                Stmt::CopyBytes(a, b, n) => {
                    operand(a)?;
                    operand(b)?;
                    operand(n)?;
                }
                Stmt::Block(_)
                | Stmt::Loop(..)
                | Stmt::Break(_)
                | Stmt::Continue(_)
                | Stmt::Unreachable
                | Stmt::Abort
                | Stmt::End(_) => {}
            }
        }
        Ok(f)
    }
}

pub(crate) fn mode(m: c::Mode) -> Mode {
    match m {
        c::Mode::Val => Mode::Value,
        c::Mode::Shr => Mode::Shared,
        c::Mode::Mut => Mode::Mutable,
    }
}

/// How deeply a type nests: 1 for a type with no type in it.
fn ty_depth(t: &Ty) -> usize {
    1 + match t {
        Ty::Ptr { target } => ty_depth(target),
        Ty::Array { elem, .. } | Ty::Slice { elem } => ty_depth(elem),
        Ty::Tuple { elems } => elems.iter().map(ty_depth).max().unwrap_or(0),
        Ty::Named { args, .. } | Ty::Assoc { args, .. } => {
            args.iter().map(ty_depth).max().unwrap_or(0)
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => params
            .iter()
            .chain(std::iter::once(&**ret))
            .map(ty_depth)
            .max()
            .unwrap_or(0),
        _ => 0,
    }
}

/// The deepest type argument an instance may take. A generic function that
/// calls itself at ever larger types would ask for instances without end,
/// so compiling it once per argument stops here.
const INSTANCE_DEPTH: usize = 64;

/// The error of an instance whose function asks for instances at ever
/// larger types.
fn unbounded(f: &str) -> crate::Error {
    crate::Error {
        kind: crate::ErrorKind::Unsupported,
        function: None,
        message: format!(
            "{f} is called at ever larger types, so it cannot be compiled once per type"
        ),
        path: vec![],
    }
}
