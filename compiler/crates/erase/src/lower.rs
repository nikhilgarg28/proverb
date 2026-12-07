use super::*;
use proverb_core as c;

#[derive(Clone, Copy)]
enum Binding {
    Local(LocalId),
    Alias(Place),
    Infer,
    Ghost,
}
#[derive(Clone, Copy)]
struct Change<'p> {
    name: &'p str,
    old: Option<Binding>,
    new: Option<Binding>,
}
struct Loop<'p> {
    name: &'p str,
    id: usize,
    checkpoint: usize,
    exits: Vec<Vec<Change<'p>>>,
}

struct Lower<'a, 'p> {
    checked: &'a LoweringInput<'p>,
    decl: &'p c::FnDecl,
    /// For a generated layout callback, the output parameter for each selected field.
    projection_outputs: Option<&'a dictionary::ProjectionOutputs>,
    locals: Vec<Local>,
    slots: FxMap<(&'p str, TypeId), LocalId>,
    env: FxMap<&'p str, Binding>,
    changes: Vec<Change<'p>>,
    loops: Vec<Loop<'p>>,
    next_loop: usize,
    extra_types: Vec<Type>,
    type_ids: FxMap<Type, TypeId>,
    statements: Vec<Stmt>,
    pending: Vec<StmtId>,
}

impl<'a, 'p> Lower<'a, 'p> {
    fn empty_drop(&self, ty: TypeId) -> bool {
        match self.node(ty) {
            Type::U32
            | Type::Integer { .. }
            | Type::Bool
            | Type::Char
            | Type::Float(_)
            | Type::Unit
            | Type::Pointer(_)
            | Type::FnPtr(..) => true,
            Type::Struct(i) => self.checked.program.structs[*i].discard,
            Type::Enum(i) => self.checked.source.enums[*i].plain,
            Type::Array(t, _) => self.empty_drop(*t),
            Type::Slice(_) => false,
        }
    }
    fn bind(&mut self, name: &'p str, new: Option<Binding>) {
        let old = match new {
            Some(b) => self.env.insert(name, b),
            None => self.env.remove(name),
        };
        self.changes.push(Change { name, old, new });
    }
    fn rollback(&mut self, checkpoint: usize) {
        while self.changes.len() > checkpoint {
            let c = self.changes.pop().unwrap();
            match c.old {
                Some(b) => {
                    self.env.insert(c.name, b);
                }
                None => {
                    self.env.remove(c.name);
                }
            }
        }
    }
    fn replay(&mut self, changes: &[Change<'p>]) {
        for c in changes {
            self.bind(c.name, c.new);
        }
    }
    fn slot(&mut self, name: &'p str, ty: TypeId) -> LocalId {
        let id = *self.slots.entry((name, ty)).or_insert_with(|| {
            let id = LocalId(self.locals.len());
            self.locals.push(Local {
                name: name.to_string(),
                ty,
            });
            id
        });
        self.bind(name, Some(Binding::Local(id)));
        id
    }
    fn local(&self, name: &str) -> Result<LocalId> {
        match self.env.get(name) {
            Some(Binding::Local(id)) => Ok(*id),
            _ => Err(Error::new(format!("{name} has no runtime storage"))),
        }
    }
    fn node(&self, ty: TypeId) -> &Type {
        let base = self.checked.program.types.len();
        if ty.0 < base {
            &self.checked.program.types[ty.0]
        } else {
            &self.extra_types[ty.0 - base]
        }
    }
    fn pointer_type(&mut self, target: TypeId) -> TypeId {
        let ty = Type::Pointer(target);
        if let Some(id) = self
            .checked
            .types
            .get(&ty)
            .or_else(|| self.type_ids.get(&ty))
        {
            return *id;
        }
        let id = TypeId(self.checked.program.types.len() + self.extra_types.len());
        self.extra_types.push(ty.clone());
        self.type_ids.insert(ty, id);
        id
    }
    fn type_id(&self, ty: Type) -> Result<TypeId> {
        self.checked
            .types
            .get(&ty)
            .copied()
            .ok_or_else(|| Error::new("type missing from runtime declarations"))
    }
    fn place(&self, p: &c::Place) -> Result<Place> {
        if !p.is_static()
            && let Some(Binding::Alias(alias)) = self.env.get(p.root())
        {
            if matches!(p, c::Place::Loc(_)) {
                return Ok(*alias);
            }
            return match (*alias, p) {
                (Place::Local(id) | Place::Deref(id), c::Place::Field(_, name)) => {
                    let Type::Struct(shape) = self.node(self.place_ty(*alias)) else {
                        return Err(Error::new("field of a non-struct hold"));
                    };
                    let field = self.checked.program.structs[*shape]
                        .fields
                        .iter()
                        .position(|field| field.name == *name)
                        .ok_or_else(|| Error::new("missing held field"))?;
                    Ok(if matches!(alias, Place::Deref(_)) {
                        Place::DerefField(id, field)
                    } else {
                        Place::Field(id, field)
                    })
                }
                (Place::Local(id), c::Place::Elem(_, ix)) => {
                    Ok(Place::Element(id, self.index(ix)?))
                }
                (Place::Deref(id), c::Place::Elem(_, ix)) => {
                    Ok(Place::DerefElement(id, self.index(ix)?))
                }
                _ => Err(Error::new("this projection of a hold is not implemented")),
            };
        }
        if p.is_static() {
            let i = self
                .checked
                .program
                .statics
                .iter()
                .position(|s| s.name == p.root())
                .ok_or_else(|| Error::new("unknown static"))?;
            return match p {
                c::Place::Stat(_) => Ok(Place::Static(i)),
                c::Place::Elem(_, ix) => Ok(Place::StaticElement(i, self.index(ix)?)),
                _ => Err(Error::new("unsupported static projection")),
            };
        }
        let id = self.local(p.root())?;
        match p {
            c::Place::Loc(_) => Ok(Place::Local(id)),
            c::Place::Elem(_, ix) => Ok(Place::Element(id, self.index(ix)?)),
            c::Place::Range(..) | c::Place::Stat(..) => Err(Error::new("this place needs a view")),
            c::Place::Field(_, name) => {
                let Type::Struct(s) = self.node(self.locals[id.0].ty) else {
                    return Err(Error::new("field of a non-struct"));
                };
                let field = self.checked.program.structs[*s]
                    .fields
                    .iter()
                    .position(|f| f.name == *name)
                    .ok_or_else(|| Error::new(format!("{name} is not a runtime field")))?;
                Ok(Place::Field(id, field))
            }
        }
    }
    fn call_args(&mut self, params: &[c::Param], args: &[c::Arg]) -> Result<Vec<Arg>> {
        if args.len() != params.len() {
            return Err(Error::new("wrong runtime argument count"));
        }
        let mut lowered = Vec::new();
        for (a, p) in args.iter().zip(params) {
            if self.checked.ty(&p.ty)?.is_none() {
                continue;
            }
            lowered.push(match a {
                c::Arg::Val(o) => Arg::Value(self.operand(o)?),
                c::Arg::Shr(p) => Arg::Shared(self.borrow_place(p)?),
                c::Arg::Mut(p) => Arg::Mutable(self.borrow_place(p)?),
            });
        }
        Ok(lowered)
    }

    fn borrow_place(&mut self, p: &c::Place) -> Result<Place> {
        let (base, lo, hi) = match p {
            c::Place::Range(root, lo, hi) => {
                let base = self.place(&root.place())?;
                (base, self.index(lo)?, self.index(hi)?)
            }
            c::Place::Stat(name)
                if self
                    .checked
                    .source
                    .static_(name)
                    .is_some_and(|d| d.ty == c::Ty::Str) =>
            {
                let base = self.place(p)?;
                let Type::Array(_, len) = self.node(self.place_ty(base)) else {
                    return Err(Error::new("a text literal needs a byte array"));
                };
                (base, Index::Literal(0), Index::Literal(*len))
            }
            _ => return self.place(p),
        };
        let element = match self.node(self.place_ty(base)) {
            Type::Array(t, _) | Type::Slice(t) => *t,
            _ => return Err(Error::new("range needs an array or slice")),
        };
        let ty = self.type_id(Type::Slice(element))?;
        let tmp = LocalId(self.locals.len());
        self.locals.push(Local {
            name: format!("_slice{}", tmp.0),
            ty,
        });
        let stmt = StmtId(self.statements.len());
        self.statements
            .push(Stmt::Assign(Place::Local(tmp), Value::Range(base, lo, hi)));
        self.pending.push(stmt);
        Ok(Place::Local(tmp))
    }
    fn index(&self, ix: &c::Ix) -> Result<Index> {
        Ok(match ix {
            c::Ix::Lit(i) => Index::Literal(*i),
            c::Ix::Loc(x) => match self.env.get(x.as_str()) {
                Some(Binding::Local(id) | Binding::Alias(Place::Local(id))) => Index::Local(*id),
                Some(Binding::Alias(Place::Deref(id))) => Index::Deref(*id),
                _ => return Err(Error::new(format!("{x} has no addressable index value"))),
            },
        })
    }
    fn place_ty(&self, p: Place) -> TypeId {
        match p {
            Place::Static(i) => self.checked.program.statics[i].ty,
            Place::StaticElement(i, _) => match self.node(self.checked.program.statics[i].ty) {
                Type::Array(t, _) => *t,
                _ => unreachable!(),
            },
            Place::Local(id) => self.locals[id.0].ty,
            Place::Deref(id) | Place::Element(id, _) => match self.node(self.locals[id.0].ty) {
                Type::Pointer(t) | Type::Array(t, _) | Type::Slice(t) => *t,
                _ => unreachable!(),
            },
            Place::DerefElement(id, _) => match self.node(self.place_ty(Place::Deref(id))) {
                Type::Array(t, _) | Type::Slice(t) => *t,
                _ => unreachable!(),
            },
            Place::Field(id, f) | Place::DerefField(id, f) => {
                let owner = if matches!(p, Place::DerefField(..)) {
                    self.place_ty(Place::Deref(id))
                } else {
                    self.locals[id.0].ty
                };
                let Type::Struct(s) = self.node(owner) else {
                    unreachable!()
                };
                self.checked.program.structs[*s].fields[f].ty
            }
        }
    }
    fn operand(&self, o: &c::Operand) -> Result<Operand> {
        Ok(match o {
            c::Operand::Copy(c::Place::Stat(n)) => {
                match self.checked.source.static_(n).map(|s| &s.init) {
                    Some(c::Term::Nat(n)) => Operand::U32(
                        (*n).try_into()
                            .map_err(|_| Error::new("static literal outside u32"))?,
                    ),
                    Some(c::Term::Bool(b)) => Operand::Bool(*b),
                    _ => return Err(Error::new("this static initializer is not implemented")),
                }
            }
            c::Operand::Copy(p) | c::Operand::Move(p) => Operand::Read(self.place(p)?),
            c::Operand::Nat(n) => Operand::U32(
                (*n).try_into()
                    .map_err(|_| Error::new("runtime literal is outside u32"))?,
            ),
            c::Operand::Integer(bits, signed, n) | c::Operand::TargetInteger(bits, signed, n) => {
                if *bits == 32 && !signed {
                    Operand::U32(n.parse().map_err(|_| Error::new("invalid u32 literal"))?)
                } else {
                    Operand::Integer {
                        bits: *bits,
                        signed: *signed,
                        value: IntegerValue::parse(n, *signed)
                            .ok_or_else(|| Error::new("invalid integer literal"))?,
                    }
                }
            }
            c::Operand::FnInstance(_) => {
                return Err(Error::new(
                    "generic function addresses must be compiled before erasure",
                ));
            }
            c::Operand::FnAddr(n) => Operand::Function(self.checked.functions[n.as_str()]),
            c::Operand::Bool(b) => Operand::Bool(*b),
            c::Operand::Char(n) => Operand::Char(*n),
            c::Operand::Unit => Operand::Unit,
        })
    }
    fn operand_ty(&self, o: Operand) -> TypeId {
        match o {
            Operand::Function(id) => {
                let f = &self.checked.source.fns[id];
                self.checked
                    .ty(&c::Ty::FnPtr(
                        f.params.iter().map(|p| (p.mode, p.ty.clone())).collect(),
                        Box::new(f.ret.clone()),
                    ))
                    .unwrap()
                    .unwrap()
            }
            Operand::Read(p) => self.place_ty(p),
            Operand::Integer { bits, signed, .. } => {
                self.checked.types[&Type::Integer { bits, signed }]
            }
            Operand::U32(_) => self.checked.types[&Type::U32],
            Operand::Bool(_) => self.checked.types[&Type::Bool],
            Operand::Char(_) => self.checked.types[&Type::Char],
            Operand::Unit => self.checked.types[&Type::Unit],
        }
    }
    fn value(&mut self, r: &c::RVal) -> Result<(Value, TypeId)> {
        Ok(match r {
            c::RVal::Instance(..) | c::RVal::Construct(..) | c::RVal::Variant(..) => {
                return Err(Error::new(
                    "generic operations must be compiled before erasure",
                ));
            }
            c::RVal::Use(o) => {
                let o = self.operand(o)?;
                (Value::Use(o), self.operand_ty(o))
            }
            c::RVal::Unary(op, a) => {
                let operand = self.operand(a)?;
                let (value, result) = match op {
                    c::UnaryOp::CharCode => (Value::CharConversion(operand), Type::U32),
                    c::UnaryOp::CharFrom => (Value::CharConversion(operand), Type::Char),
                    c::UnaryOp::FloatFromBits | c::UnaryOp::FloatToBits => {
                        let result = match self.node(self.operand_ty(operand)) {
                            Type::U32 => Type::Float(32),
                            Type::Integer {
                                bits: 64,
                                signed: false,
                            } => Type::Float(64),
                            Type::Float(32) => Type::U32,
                            Type::Float(64) => Type::Integer {
                                bits: 64,
                                signed: false,
                            },
                            _ => return Err(Error::new("invalid float bit conversion")),
                        };
                        (Value::FloatBitConversion(operand), result)
                    }
                };
                (value, self.type_id(result)?)
            }
            c::RVal::Prim(op, a, b) => {
                let op = match proverb_core::intern::integer_op(op)
                    .map_or(op.as_str(), |(base, _, _)| base)
                {
                    "add" => Op::Add,
                    "sub" => Op::Sub,
                    "mul" => Op::Mul,
                    "div" => Op::Div,
                    "mod" => Op::Mod,
                    "shl32" | "shl" => Op::Shl,
                    "shr32" | "shr" => Op::Shr,
                    "band" => Op::BitAnd,
                    "bor" => Op::BitOr,
                    "bxor" => Op::BitXor,
                    "eq" => Op::Eq,
                    "lt" => Op::Lt,
                    "ne" => Op::Ne,
                    _ => return Err(Error::new(format!("unsupported primitive {op}"))),
                };
                let a = self.operand(a)?;
                let b = self.operand(b)?;
                let ty = if matches!(op, Op::Eq | Op::Lt | Op::Ne) {
                    self.type_id(Type::Bool)?
                } else {
                    self.operand_ty(a)
                };
                (Value::Prim(op, a, b), ty)
            }
            c::RVal::Call(name, args, _, _) => {
                let id = *self
                    .checked
                    .functions
                    .get(name.as_str())
                    .ok_or_else(|| Error::new("unknown function"))?;
                let f = &self.checked.source.fns[id];
                if f.body.is_none()
                    && (name.starts_with("Lending.exit.") || name.starts_with("LendingMut.exit."))
                    && self.checked.source.is_exit(name)
                {
                    if f.ret != c::Ty::Unit {
                        return Err(Error::new("model scope exit must return unit"));
                    }
                    return Ok((Value::Use(Operand::Unit), self.type_id(Type::Unit)?));
                }
                let lowered = self.call_args(&f.params, args)?;
                (
                    Value::Call(id, lowered),
                    self.checked
                        .ty(&f.ret)?
                        .ok_or_else(|| Error::new("logical runtime result"))?,
                )
            }
            c::RVal::Struct(name, fields) => {
                let id = self.checked.structs[name.as_str()];
                let fields = fields
                    .iter()
                    .map(|(_, o)| self.operand(o))
                    .collect::<Result<_>>()?;
                (Value::Struct(id, fields), self.type_id(Type::Struct(id))?)
            }
            c::RVal::Enum(name, variant, fields) => {
                let id = self.checked.enums[name.as_str()];
                let v = self.checked.program.enums[id]
                    .variants
                    .iter()
                    .position(|v| v.name == *variant)
                    .ok_or_else(|| Error::new("unknown variant"))?;
                let fields = fields
                    .iter()
                    .map(|o| self.operand(o))
                    .collect::<Result<_>>()?;
                (Value::Enum(id, v, fields), self.type_id(Type::Enum(id))?)
            }
            c::RVal::Array(os) => {
                let os = os
                    .iter()
                    .map(|o| self.operand(o))
                    .collect::<Result<Vec<_>>>()?;
                let t = os
                    .first()
                    .map(|o| self.operand_ty(*o))
                    .ok_or_else(|| Error::new("empty array needs an explicit element type"))?;
                (
                    Value::Array(os.clone()),
                    self.type_id(Type::Array(t, os.len() as u64))?,
                )
            }
            c::RVal::EmptyArray(t) => {
                let t = self
                    .checked
                    .ty(t)?
                    .ok_or_else(|| Error::new("erased array element"))?;
                (Value::Array(vec![]), self.type_id(Type::Array(t, 0))?)
            }
            c::RVal::ArrayRepeat(o, n) => {
                let o = self.operand(o)?;
                (
                    Value::ArrayRepeat(o),
                    self.type_id(Type::Array(self.operand_ty(o), *n))?,
                )
            }
            c::RVal::Len(p) => {
                let bits = self
                    .checked
                    .source
                    .target
                    .map_or(32, |t| t.pointer_width.bits());
                let ty = self.type_id(if bits == 32 {
                    Type::U32
                } else {
                    Type::Integer {
                        bits,
                        signed: false,
                    }
                })?;
                if let c::Place::Range(_, c::Ix::Lit(lo), c::Ix::Lit(hi)) = p {
                    // The checker has already established lo <= hi and that
                    // both endpoints lie within the array or slice.
                    let length = hi - lo;
                    let o = if bits == 32 {
                        Operand::U32(
                            length
                                .try_into()
                                .map_err(|_| Error::new("length exceeds u32"))?,
                        )
                    } else {
                        Operand::Integer {
                            bits,
                            signed: false,
                            value: IntegerValue::Unsigned(length.into()),
                        }
                    };
                    (Value::Use(o), ty)
                } else {
                    (Value::Len(self.borrow_place(p)?, bits), ty)
                }
            }
            c::RVal::CallPtr(o, args) => {
                let o = self.operand(o)?;
                let Type::FnPtr(_, ret) = self.node(self.operand_ty(o)).clone() else {
                    return Err(Error::new("indirect call needs a function pointer"));
                };
                let args = args
                    .iter()
                    .map(|a| {
                        Ok(match a {
                            c::Arg::Val(o) => Arg::Value(self.operand(o)?),
                            c::Arg::Shr(p) => Arg::Shared(self.borrow_place(p)?),
                            c::Arg::Mut(p) => Arg::Mutable(self.borrow_place(p)?),
                        })
                    })
                    .collect::<Result<_>>()?;
                (Value::CallPtr(o, args), ret)
            }
            c::RVal::Deref(name, _) => {
                let id = self.local(name)?;
                let Type::Pointer(ty) = self.node(self.locals[id.0].ty) else {
                    return Err(Error::new("load from non-pointer"));
                };
                (Value::Load(id), *ty)
            }
        })
    }

    fn projection_store(&self, parameter: usize, address: LocalId) -> Result<Stmt> {
        let output = self
            .decl
            .params
            .get(parameter)
            .ok_or_else(|| Error::new("missing projection output parameter"))?;
        let target = self.local(&output.name)?;
        Ok(Stmt::Assign(
            Place::Local(target),
            Value::PointerCast(
                Operand::Read(Place::Local(address)),
                self.locals[target.0].ty,
            ),
        ))
    }

    fn assignment(&mut self, place: &'p c::Place, value: Value, ty: TypeId) -> Result<Stmt> {
        if let c::Place::Loc(name) = place
            && matches!(self.env.get(name.as_str()), Some(Binding::Infer))
        {
            self.slot(name, ty);
        }
        let place = self.place(place)?;
        if self.place_ty(place) != ty {
            return Err(Error::new("assignment changes erased type"));
        }
        Ok(Stmt::Assign(place, value))
    }

    /// The bool is fallthrough, so dead code (which the core checker does
    /// not inspect) never reaches code generation.
    fn stmt(&mut self, s: &'p c::Stmt) -> Result<(StmtId, bool)> {
        let empty = || (Stmt::Block(Vec::new()), true);
        let (stmt, flow) = match s {
            c::Stmt::Drop(p) => {
                if matches!(self.env.get(p.root()), Some(Binding::Ghost)) {
                    empty()
                } else {
                    let place = self.place(p)?;
                    if !self.empty_drop(self.place_ty(place)) {
                        return Err(Error::new(
                            "a nontrivial Discard implementation needs runtime drop glue",
                        ));
                    }
                    empty()
                }
            }
            c::Stmt::TokenStep(step) => match step.as_ref() {
                c::TokenStep::RuntimeReturn(value, ..) => {
                    (Stmt::Return(self.operand(value)?), false)
                }
                c::TokenStep::RuntimeCall(destination, name, args, ..) => {
                    let (value, ty) =
                        self.value(&c::RVal::Call(name.clone(), args.clone(), vec![], vec![]))?;
                    (self.assignment(destination, value, ty)?, true)
                }
                c::TokenStep::RuntimeCallInstance(..) => {
                    return Err(Error::new(
                        "a runtime token call instance needs generic lowering",
                    ));
                }
                _ => empty(),
            },
            c::Stmt::LogicalIf(..) => {
                return Err(Error::new(
                    "an erased logical condition has no runtime lowering",
                ));
            }
            c::Stmt::Skip
            | c::Stmt::Step(..)
            | c::Stmt::Take(..)
            | c::Stmt::Put(..)
            | c::Stmt::Destruct(..)
            | c::Stmt::Let(..)
            | c::Stmt::Unpack(..)
            | c::Stmt::Pack(..)
            | c::Stmt::Prove(..)
            | c::Stmt::Unlend(..) => empty(),
            c::Stmt::Block(ss) => {
                let mut out = Vec::new();
                let mut flow = true;
                for s in ss {
                    let (s, next) = self.stmt(s)?;
                    if s.0 != 0 {
                        out.push(s);
                    }
                    flow = next;
                    if !flow {
                        break;
                    }
                }
                (Stmt::Block(out), flow)
            }
            c::Stmt::Var(name, c::Ty::Named(n)) if n == "_" => {
                self.bind(name, Some(Binding::Infer));
                empty()
            }
            c::Stmt::Var(name, ty) => {
                match self.checked.ty(ty)? {
                    Some(t) => {
                        self.slot(name, t);
                    }
                    None => self.bind(name, Some(Binding::Ghost)),
                }
                empty()
            }
            c::Stmt::Assign(p, r) => {
                let (v, ty) = self.value(r)?;
                (self.assignment(p, v, ty)?, true)
            }
            c::Stmt::Ite(o, a, b) => {
                let o = self.operand(o)?;
                let checkpoint = self.changes.len();
                let (a, af) = self.stmt(a)?;
                let ac = if af {
                    self.changes[checkpoint..].to_vec()
                } else {
                    Vec::new()
                };
                self.rollback(checkpoint);
                let (b, bf) = self.stmt(b)?;
                if !bf {
                    self.rollback(checkpoint);
                    if af {
                        self.replay(&ac);
                    }
                }
                (Stmt::If(o, a, b), af || bf)
            }
            c::Stmt::CaseE(_, arms) | c::Stmt::CasePlace(_, _, arms) => {
                let (o, tag_place) = match s {
                    c::Stmt::CaseE(o, _) => (self.operand(o)?, None),
                    c::Stmt::CasePlace(access, p, _) => {
                        let place = self.place(p)?;
                        (Operand::Read(place), Some((*access, place)))
                    }
                    _ => unreachable!(),
                };
                if *self.node(self.operand_ty(o)) == Type::Bool {
                    let yes = arms
                        .iter()
                        .find(|a| a.variant == "true")
                        .ok_or_else(|| Error::new("missing true arm"))?;
                    let no = arms
                        .iter()
                        .find(|a| a.variant == "false")
                        .ok_or_else(|| Error::new("missing false arm"))?;
                    let checkpoint = self.changes.len();
                    let (a, af) = self.stmt(&yes.body)?;
                    let ac = self.changes[checkpoint..].to_vec();
                    self.rollback(checkpoint);
                    let (b, bf) = self.stmt(&no.body)?;
                    if !bf {
                        self.rollback(checkpoint);
                        if af {
                            self.replay(&ac);
                        }
                    }
                    let id = StmtId(self.statements.len());
                    self.statements.push(Stmt::If(o, a, b));
                    return Ok((id, af || bf));
                }
                let Type::Enum(id) = *self.node(self.operand_ty(o)) else {
                    return Err(Error::new("case on non-enum"));
                };
                let decl = &self.checked.source.enums[id];
                let checkpoint = self.changes.len();
                let mut out = Vec::new();
                let mut exit = None;
                let mut seen = vec![false; decl.variants.len()];
                let binds_addresses = matches!(
                    tag_place,
                    Some((
                        c::CaseAccess::ShareBound | c::CaseAccess::Borrow(c::Mode::Mut),
                        _
                    ))
                );
                let outputs = if binds_addresses {
                    match self.projection_outputs.take() {
                        Some(dictionary::ProjectionOutputs::Case(arms)) => Some(arms),
                        Some(_) => return Err(Error::new("expected case projection outputs")),
                        None => None,
                    }
                } else {
                    None
                };
                if outputs.is_some_and(|xs| xs.len() != arms.len()) {
                    return Err(Error::new(
                        "projection callback arm count differs from its layout",
                    ));
                }
                for (index, arm) in arms.iter().enumerate() {
                    self.rollback(checkpoint);
                    let v = decl
                        .variants
                        .iter()
                        .position(|(v, _)| *v == arm.variant)
                        .ok_or_else(|| Error::new("unknown case arm"))?;
                    if seen[v] {
                        return Err(Error::new("duplicate case arm"));
                    }
                    seen[v] = true;
                    let mut binds = Vec::new();
                    for (name, ty) in arm.binds.iter().zip(&decl.variants[v].1) {
                        if let Some(t) = self.checked.ty(ty)? {
                            if binds_addresses {
                                let ptr = self.pointer_type(t);
                                let local = self.slot(name, ptr);
                                self.bind(name, Some(Binding::Alias(Place::Deref(local))));
                                binds.push(local);
                            } else {
                                binds.push(self.slot(name, t));
                            }
                        } else {
                            self.bind(name, Some(Binding::Ghost));
                        }
                    }
                    let (mut body, flow) = self.stmt(&arm.body)?;
                    if let Some(outputs) = outputs {
                        if outputs[index].len() != binds.len() {
                            return Err(Error::new(
                                "projection callback payload differs from its layout",
                            ));
                        }
                        let mut code = vec![body];
                        for (&field, &parameter) in binds.iter().zip(&outputs[index]) {
                            let store = self.projection_store(parameter, field)?;
                            code.push(StmtId(self.statements.len()));
                            self.statements.push(store);
                        }
                        body = StmtId(self.statements.len());
                        self.statements.push(Stmt::Block(code));
                    }
                    if flow && exit.is_none() {
                        exit = Some(self.changes[checkpoint..].to_vec());
                    }
                    out.push(Arm {
                        variant: v,
                        binds,
                        body,
                    });
                }
                self.rollback(checkpoint);
                if seen.iter().any(|v| !v) {
                    return Err(Error::new("missing case arm"));
                }
                if let Some(ref e) = exit {
                    self.replay(e);
                }
                let case = match tag_place {
                    Some((c::CaseAccess::MoveBound, place)) => Stmt::CaseMove(place, out),
                    Some((
                        c::CaseAccess::ShareBound | c::CaseAccess::Borrow(c::Mode::Mut),
                        place,
                    )) => Stmt::CaseShared(place, out),
                    Some((c::CaseAccess::Borrow(_), place)) => Stmt::CasePlace(place, out),
                    None => Stmt::Case(o, out),
                };
                (case, exit.is_some())
            }
            c::Stmt::Loop(name, body) => {
                let checkpoint = self.changes.len();
                let id = self.next_loop;
                self.next_loop += 1;
                self.loops.push(Loop {
                    name,
                    id,
                    checkpoint,
                    exits: Vec::new(),
                });
                let (body, _) = self.stmt(body)?;
                let loop_ = self.loops.pop().unwrap();
                self.rollback(checkpoint);
                if let Some(e) = loop_.exits.first() {
                    self.replay(e);
                }
                (Stmt::Loop(id, body), !loop_.exits.is_empty())
            }
            c::Stmt::Brk(name) | c::Stmt::Cont(name) => {
                let pos = self
                    .loops
                    .iter()
                    .rposition(|l| l.name == name)
                    .ok_or_else(|| Error::new("loop label is not in scope"))?;
                let loop_ = &mut self.loops[pos];
                let id = loop_.id;
                if matches!(s, c::Stmt::Brk(_)) {
                    loop_.exits.push(self.changes[loop_.checkpoint..].to_vec());
                    (Stmt::Break(id), false)
                } else {
                    (Stmt::Continue(id), false)
                }
            }
            c::Stmt::ReturnPlace(p, _) => {
                let place = self.place(p)?;
                let ty = self.pointer_type(self.place_ty(place));
                let pointer = LocalId(self.locals.len());
                self.locals.push(Local {
                    name: "returned address".into(),
                    ty,
                });
                self.pending.push(StmtId(self.statements.len()));
                self.statements
                    .push(Stmt::Assign(Place::Local(pointer), Value::Address(place)));
                (Stmt::Return(Operand::Read(Place::Local(pointer))), false)
            }
            c::Stmt::Ret(o, _) => (Stmt::Return(self.operand(o)?), false),
            c::Stmt::EliminateFalse => (Stmt::Unreachable, false),
            c::Stmt::Abort => (Stmt::Abort, false),
            c::Stmt::Assert(o) => (Stmt::Assert(self.operand(o)?), true),
            c::Stmt::End(name) => {
                let b = self.env.get(name.as_str()).copied();
                self.bind(name, None);
                match b {
                    Some(Binding::Local(id)) => (Stmt::End(id), true),
                    _ => empty(),
                }
            }
            c::Stmt::Hold(name, _, p) => {
                let p = self.borrow_place(p)?;
                if let Some(dictionary::ProjectionOutputs::Hold(parameter)) =
                    self.projection_outputs
                {
                    self.projection_outputs = None;
                    let ty = self.pointer_type(self.place_ty(p));
                    let pointer = self.slot(name, ty);
                    self.pending.push(StmtId(self.statements.len()));
                    self.statements
                        .push(Stmt::Assign(Place::Local(pointer), Value::Address(p)));
                    (self.projection_store(*parameter, pointer)?, true)
                } else {
                    match p {
                        Place::Local(_) | Place::Deref(_) => {
                            self.bind(name, Some(Binding::Alias(p)));
                            empty()
                        }
                        _ => {
                            // Keep the address reached at this hold. A later projection
                            // starts from it, even if an index local has since changed.
                            let ty = self.pointer_type(self.place_ty(p));
                            let pointer = self.slot(name, ty);
                            self.bind(name, Some(Binding::Alias(Place::Deref(pointer))));
                            (Stmt::Assign(Place::Local(pointer), Value::Address(p)), true)
                        }
                    }
                }
            }
            c::Stmt::Release(name) => {
                self.bind(name, None);
                empty()
            }
            c::Stmt::HoldCall(name, callee, args, _, _) => {
                let f = self
                    .checked
                    .source
                    .fn_(callee)
                    .ok_or_else(|| Error::new("unknown accessor"))?;
                if f.body.is_some() && f.ret_mode != c::Mode::Val {
                    let pointee = self.checked.ty(&f.ret)?.ok_or_else(|| {
                        Error::new("a logical accessor result has no runtime address")
                    })?;
                    let ty = self.pointer_type(pointee);
                    let arguments = self.call_args(&f.params, args)?;
                    let pointer = self.slot(name, ty);
                    self.bind(name, Some(Binding::Alias(Place::Deref(pointer))));
                    let call = Stmt::Assign(
                        Place::Local(pointer),
                        Value::Call(self.checked.functions[callee.as_str()], arguments),
                    );
                    if let Some(dictionary::ProjectionOutputs::Hold(parameter)) =
                        self.projection_outputs
                    {
                        self.projection_outputs = None;
                        self.pending.push(StmtId(self.statements.len()));
                        self.statements.push(call);
                        (self.projection_store(*parameter, pointer)?, true)
                    } else {
                        (call, true)
                    }
                } else {
                    if let Some(mode) = f.intrinsic.and_then(c::Intrinsic::lifetime_accessor) {
                        let pointee = self.checked.ty(&f.ret)?.ok_or_else(|| {
                            Error::new("a reference accessor requires a runtime place")
                        })?;
                        let pointer_ty = self.pointer_type(pointee);
                        let callee = self.checked.functions[callee.as_str()];
                        let value = match (mode, args.as_slice()) {
                            (c::Mode::Shr, [c::Arg::Val(reference)]) => {
                                let reference = self.operand(reference)?;
                                if let Operand::Read(Place::Local(local)) = reference {
                                    Value::Use(Operand::Read(Place::Field(local, 0)))
                                } else {
                                    Value::Call(callee, vec![Arg::Value(reference)])
                                }
                            }
                            (c::Mode::Mut, [c::Arg::Mut(reference)]) => {
                                let reference = self.borrow_place(reference)?;
                                if let Place::Local(local) = reference {
                                    Value::Use(Operand::Read(Place::Field(local, 0)))
                                } else {
                                    Value::Call(callee, vec![Arg::Mutable(reference)])
                                }
                            }
                            _ => return Err(Error::new("invalid reference accessor argument")),
                        };
                        let pointer = self.slot(name, pointer_ty);
                        let statement = StmtId(self.statements.len());
                        self.statements
                            .push(Stmt::Assign(Place::Local(pointer), value));
                        self.bind(name, Some(Binding::Alias(Place::Deref(pointer))));
                        return Ok((statement, true));
                    }
                    if f.body.is_some() {
                        return Err(Error::new("defined accessors are not implemented"));
                    }
                    let p = if (callee.starts_with("lend.") || callee.starts_with("lend_mut."))
                        && args.len() == 1
                    {
                        let name = f
                            .ret
                            .decl_name()
                            .ok_or_else(|| Error::new("invalid model lending result"))?;
                        if self.checked.model_view(name).is_none() {
                            return Err(Error::new("invalid model lending result"));
                        }
                        let place = match &args[0] {
                            c::Arg::Shr(p) | c::Arg::Mut(p) => self.place(p)?,
                            _ => return Err(Error::new("invalid model lending binding")),
                        };
                        if self.checked.ty(&f.ret)? != Some(self.place_ty(place)) {
                            return Err(Error::new("model lending binding changes runtime type"));
                        }
                        place
                    } else if (callee.starts_with("Ref.deref.")
                        || callee.starts_with("RefMut.deref."))
                        && args.len() == 1
                    {
                        let c::Arg::Val(o) = &args[0] else {
                            return Err(Error::new("invalid model deref binding"));
                        };
                        let o = self.operand(o)?;
                        let ty = self.operand_ty(o);
                        let Type::Pointer(target) = self.node(ty) else {
                            return Err(Error::new("invalid model reference layout"));
                        };
                        if self.checked.ty(&f.ret)? != Some(*target) {
                            return Err(Error::new("model dereference result has the wrong type"));
                        }
                        let id = self.slot(name, ty);
                        let s = StmtId(self.statements.len());
                        self.statements
                            .push(Stmt::Assign(Place::Local(id), Value::Use(o)));
                        self.bind(name, Some(Binding::Alias(Place::Deref(id))));
                        return Ok((s, true));
                    } else {
                        return Err(Error::new("no runtime accessor binding was supplied"));
                    };
                    self.bind(name, Some(Binding::Alias(p)));
                    empty()
                }
            }
            c::Stmt::Enter(name, callee, held, _) => {
                let f = self
                    .checked
                    .source
                    .fn_(callee)
                    .ok_or_else(|| Error::new("unknown scope enter"))?;
                if f.intrinsic.is_some_and(c::Intrinsic::lifetime_entry) {
                    let place = self.place(&c::Place::Loc(held.clone()))?;
                    let ty = self
                        .checked
                        .ty(&f.ret)?
                        .ok_or_else(|| Error::new("missing shared reference layout"))?;
                    let local = self.slot(name, ty);
                    let callee = self.checked.functions[callee.as_str()];
                    let statement = StmtId(self.statements.len());
                    self.statements.push(Stmt::Assign(
                        Place::Local(local),
                        Value::Call(callee, vec![Arg::Shared(place)]),
                    ));
                    return Ok((statement, true));
                }
                if f.body.is_some()
                    || !(callee.starts_with("Lending.enter.")
                        || callee.starts_with("LendingMut.enter."))
                {
                    return Err(Error::new("no runtime scope binding was supplied"));
                }
                let p = self.place(&c::Place::Loc(held.clone()))?;
                let ty = self.pointer_type(self.place_ty(p));
                if self.checked.ty(&f.ret)? != Some(ty) {
                    return Err(Error::new("model scope enter result has the wrong type"));
                }
                let id = self.slot(name, ty);
                (Stmt::Assign(Place::Local(id), Value::Address(p)), true)
            }
            c::Stmt::EnterInstance(..)
            | c::Stmt::HoldCallInstance(..)
            | c::Stmt::StepInstance(..) => {
                return Err(Error::new(
                    "a statement's generic declaration instance was not prepared",
                ));
            }
            c::Stmt::Lend(name, target, _, _) => {
                let p = Place::Local(self.local(target)?);
                let ty = self.pointer_type(self.place_ty(p));
                let id = self.slot(name, ty);
                (Stmt::Assign(Place::Local(id), Value::Address(p)), true)
            }
            c::Stmt::Store(name, o, _) => (Stmt::Store(self.local(name)?, self.operand(o)?), true),
        };
        if matches!(&stmt, Stmt::Block(ss) if ss.is_empty()) && self.pending.is_empty() {
            return Ok((StmtId(0), flow));
        }
        let id = StmtId(self.statements.len());
        self.statements.push(stmt);
        if self.pending.is_empty() {
            Ok((id, flow))
        } else {
            let mut ss = std::mem::take(&mut self.pending);
            ss.push(id);
            let id = StmtId(self.statements.len());
            self.statements.push(Stmt::Block(ss));
            Ok((id, flow))
        }
    }
}

pub(super) fn function<'p>(
    checked: &LoweringInput<'p>,
    f: &'p c::FnDecl,
    projection_outputs: Option<&dictionary::ProjectionOutputs>,
) -> Result<(Function, Vec<Type>)> {
    let mut l = Lower {
        checked,
        decl: f,
        projection_outputs,
        locals: Vec::new(),
        slots: FxMap::default(),
        env: FxMap::default(),
        changes: Vec::new(),
        loops: Vec::new(),
        next_loop: 0,
        extra_types: Vec::new(),
        type_ids: FxMap::default(),
        statements: vec![Stmt::Block(Vec::new())],
        pending: Vec::new(),
    };
    let mut params = Vec::new();
    for p in &f.params {
        if let Some(ty) = checked.ty(&p.ty)? {
            let local = l.slot(&p.name, ty);
            let mode = match p.mode {
                c::Mode::Val => Mode::Value,
                c::Mode::Shr => Mode::Shared,
                c::Mode::Mut => Mode::Mutable,
            };
            params.push(Param { local, mode });
        }
    }
    let mut result = checked
        .ty(&f.ret)?
        .ok_or_else(|| Error::new("logical runtime return"))?;
    if f.body.is_some() && f.ret_mode != c::Mode::Val {
        result = l.pointer_type(result);
    }
    let body = match f.intrinsic {
        None if f.resource_step => {
            // Ghost steps are erased at the call. Reserve the function index
            // with an inert body so it cannot become an external binding.
            l.statements.push(Stmt::Return(Operand::Unit));
            Some(StmtId(1))
        }
        Some(
            c::Intrinsic::ReadSharedRef
            | c::Intrinsic::BorrowSharedRef
            | c::Intrinsic::BorrowMutableRef,
        ) => {
            let [reference] = params.as_slice() else {
                return Err(Error::new("shared reference read requires one argument"));
            };
            let Type::Struct(shape) = l.node(l.locals[reference.local.0].ty) else {
                return Err(Error::new(
                    "shared reference read requires a reference layout",
                ));
            };
            let [field] = checked.program.structs[*shape].fields.as_slice() else {
                return Err(Error::new("shared reference read has the wrong layout"));
            };
            let pointer_ty = field.ty;
            if l.node(pointer_ty) != &Type::Pointer(result) {
                return Err(Error::new("shared reference read has the wrong pointee"));
            }
            let member = Place::Field(reference.local, 0);
            if f.intrinsic.is_some_and(|i| i.lifetime_accessor().is_some()) {
                result = pointer_ty;
                l.statements.push(Stmt::Return(Operand::Read(member)));
                Some(StmtId(1))
            } else {
                let pointer = l.slot("$reference pointer", pointer_ty);
                l.statements.push(Stmt::Assign(
                    Place::Local(pointer),
                    Value::Use(Operand::Read(member)),
                ));
                l.statements
                    .push(Stmt::Return(Operand::Read(Place::Deref(pointer))));
                l.statements.push(Stmt::Block(vec![StmtId(1), StmtId(2)]));
                Some(StmtId(3))
            }
        }
        Some(c::Intrinsic::FreezeMutableRef) => {
            let [reference] = params.as_slice() else {
                return Err(Error::new("freezing requires one exclusive reference"));
            };
            let Type::Struct(shape) = *l.node(result) else {
                return Err(Error::new("freezing requires a shared reference layout"));
            };
            let frozen = l.slot("$frozen reference", result);
            l.statements.push(Stmt::Assign(
                Place::Local(frozen),
                Value::Struct(shape, vec![Operand::Read(Place::Field(reference.local, 0))]),
            ));
            l.statements
                .push(Stmt::Return(Operand::Read(Place::Local(frozen))));
            l.statements.push(Stmt::Block(vec![StmtId(1), StmtId(2)]));
            Some(StmtId(3))
        }
        Some(c::Intrinsic::EndSharedLifetime | c::Intrinsic::EndMutableLifetime) => {
            l.statements.push(Stmt::Return(Operand::Unit));
            Some(StmtId(1))
        }
        Some(c::Intrinsic::BeginSharedLifetime | c::Intrinsic::BeginMutableLifetime) => {
            let [held] = params.as_slice() else {
                return Err(Error::new("shared lending requires one held argument"));
            };
            let Type::Struct(shape) = *l.node(result) else {
                return Err(Error::new("shared lending requires a reference layout"));
            };
            let [field] = checked.program.structs[shape].fields.as_slice() else {
                return Err(Error::new("shared lending has the wrong layout"));
            };
            let pointee = l.locals[held.local.0].ty;
            if l.node(field.ty) != &Type::Pointer(pointee) {
                return Err(Error::new("shared lending has the wrong pointee"));
            }
            let pointer = l.slot("$borrow pointer", field.ty);
            let reference = l.slot("$reference", result);
            l.statements.push(Stmt::Assign(
                Place::Local(pointer),
                Value::Address(Place::Local(held.local)),
            ));
            l.statements.push(Stmt::Assign(
                Place::Local(reference),
                Value::Struct(shape, vec![Operand::Read(Place::Local(pointer))]),
            ));
            l.statements
                .push(Stmt::Return(Operand::Read(Place::Local(reference))));
            l.statements
                .push(Stmt::Block(vec![StmtId(1), StmtId(2), StmtId(3)]));
            Some(StmtId(4))
        }
        None => f
            .body
            .as_ref()
            .map(|b| l.stmt(b).map(|(s, _)| s))
            .transpose()?,
    };
    if l.projection_outputs.is_some() {
        return Err(Error::new("a projection callback did not select a variant"));
    }
    Ok((
        Function {
            name: f.name.clone(),
            linkage: f.linkage.clone(),
            params,
            result,
            locals: l.locals,
            body,
            statements: l.statements,
        },
        l.extra_types,
    ))
}
