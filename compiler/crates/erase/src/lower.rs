use super::*;
use proverb_core as c;

#[derive(Clone, Copy)]
enum Binding {
    Local(LocalId),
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
    checked: &'a Checked<'p>,
    locals: Vec<Local>,
    slots: FxMap<(&'p str, TypeId), LocalId>,
    env: FxMap<&'p str, Binding>,
    changes: Vec<Change<'p>>,
    loops: Vec<Loop<'p>>,
    next_loop: usize,
    extra_types: Vec<Type>,
    type_ids: FxMap<Type, TypeId>,
    statements: Vec<Stmt>,
}

impl<'a, 'p> Lower<'a, 'p> {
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
        let id = self.local(p.root())?;
        match p {
            c::Place::Loc(_) => Ok(Place::Local(id)),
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
    fn place_ty(&self, p: Place) -> TypeId {
        match p {
            Place::Local(id) => self.locals[id.0].ty,
            Place::Field(id, f) => {
                let Type::Struct(s) = self.node(self.locals[id.0].ty) else {
                    unreachable!()
                };
                self.checked.program.structs[*s].fields[f].ty
            }
        }
    }
    fn operand(&self, o: &c::Operand) -> Result<Operand> {
        Ok(match o {
            c::Operand::Copy(p) | c::Operand::Move(p) => Operand::Read(self.place(p)?),
            c::Operand::Nat(n) => Operand::U32(
                (*n).try_into()
                    .map_err(|_| Error::new("runtime literal is outside u32"))?,
            ),
            c::Operand::Bool(b) => Operand::Bool(*b),
            c::Operand::Unit => Operand::Unit,
        })
    }
    fn operand_ty(&self, o: Operand) -> TypeId {
        match o {
            Operand::Read(p) => self.place_ty(p),
            Operand::U32(_) => self.checked.types[&Type::U32],
            Operand::Bool(_) => self.checked.types[&Type::Bool],
            Operand::Unit => self.checked.types[&Type::Unit],
        }
    }
    fn value(&self, r: &c::RVal) -> Result<(Value, TypeId)> {
        Ok(match r {
            c::RVal::Use(o) => {
                let o = self.operand(o)?;
                (Value::Use(o), self.operand_ty(o))
            }
            c::RVal::Prim(op, a, b) => {
                let op = match op.as_str() {
                    "add" => Op::Add,
                    "sub" => Op::Sub,
                    "mul" => Op::Mul,
                    "div" => Op::Div,
                    "eq" => Op::Eq,
                    "lt" => Op::Lt,
                    "ne" => Op::Ne,
                    _ => return Err(Error::new(format!("unsupported primitive {op}"))),
                };
                let ty = if matches!(op, Op::Eq | Op::Lt | Op::Ne) {
                    Type::Bool
                } else {
                    Type::U32
                };
                (
                    Value::Prim(op, self.operand(a)?, self.operand(b)?),
                    self.type_id(ty)?,
                )
            }
            c::RVal::Call(name, args, _, _) => {
                let id = *self
                    .checked
                    .functions
                    .get(name.as_str())
                    .ok_or_else(|| Error::new("unknown function"))?;
                let f = &self.checked.source.fns[id];
                if args.len() != f.params.len() {
                    return Err(Error::new("wrong runtime argument count"));
                }
                let mut lowered = Vec::new();
                for (a, p) in args.iter().zip(&f.params) {
                    if self.checked.ty(&p.ty)?.is_none() {
                        continue;
                    }
                    lowered.push(match a {
                        c::Arg::Val(o) => Arg::Value(self.operand(o)?),
                        c::Arg::Shr(p) => Arg::Shared(self.place(p)?),
                        c::Arg::Mut(p) => Arg::Mutable(self.place(p)?),
                    });
                }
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
            c::RVal::Deref(name, _) => {
                let id = self.local(name)?;
                let Type::Pointer(ty) = self.node(self.locals[id.0].ty) else {
                    return Err(Error::new("load from non-pointer"));
                };
                (Value::Load(id), *ty)
            }
        })
    }

    /// The bool is fallthrough, so dead code (which the core checker does
    /// not inspect) never reaches code generation.
    fn stmt(&mut self, s: &'p c::Stmt) -> Result<(StmtId, bool)> {
        let empty = || (Stmt::Block(Vec::new()), true);
        let (stmt, flow) = match s {
            c::Stmt::Skip
            | c::Stmt::Step(..)
            | c::Stmt::Take(..)
            | c::Stmt::Put(..)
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
                if let c::Place::Loc(name) = p
                    && matches!(self.env.get(name.as_str()), Some(Binding::Infer))
                {
                    self.slot(name, ty);
                }
                let p = self.place(p)?;
                if self.place_ty(p) != ty {
                    return Err(Error::new("assignment changes erased type"));
                }
                (Stmt::Assign(p, v), true)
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
            c::Stmt::CaseE(o, arms) => {
                let o = self.operand(o)?;
                let Type::Enum(id) = *self.node(self.operand_ty(o)) else {
                    return Err(Error::new("case on non-enum"));
                };
                let decl = &self.checked.source.enums[id];
                let checkpoint = self.changes.len();
                let mut out = Vec::new();
                let mut exit = None;
                let mut seen = vec![false; decl.variants.len()];
                for arm in arms {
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
                            binds.push(self.slot(name, t));
                        } else {
                            self.bind(name, Some(Binding::Ghost));
                        }
                    }
                    let (body, flow) = self.stmt(&arm.body)?;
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
                (Stmt::Case(o, out), exit.is_some())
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
            c::Stmt::Ret(o, _) => (Stmt::Return(self.operand(o)?), false),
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
            c::Stmt::Lend(name, target, _, _) => {
                let p = Place::Local(self.local(target)?);
                let ty = self.pointer_type(self.place_ty(p));
                let id = self.slot(name, ty);
                (Stmt::Assign(Place::Local(id), Value::Address(p)), true)
            }
            c::Stmt::Store(name, o, _) => (Stmt::Store(self.local(name)?, self.operand(o)?), true),
        };
        if matches!(&stmt, Stmt::Block(ss) if ss.is_empty()) {
            return Ok((StmtId(0), flow));
        }
        let id = StmtId(self.statements.len());
        self.statements.push(stmt);
        Ok((id, flow))
    }
}

pub(super) fn function<'p>(
    checked: &Checked<'p>,
    f: &'p c::FnDecl,
) -> Result<(Function, Vec<Type>)> {
    let mut l = Lower {
        checked,
        locals: Vec::new(),
        slots: FxMap::default(),
        env: FxMap::default(),
        changes: Vec::new(),
        loops: Vec::new(),
        next_loop: 0,
        extra_types: Vec::new(),
        type_ids: FxMap::default(),
        statements: vec![Stmt::Block(Vec::new())],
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
    let result = checked
        .ty(&f.ret)?
        .ok_or_else(|| Error::new("logical runtime return"))?;
    let body = f
        .body
        .as_ref()
        .map(|b| l.stmt(b).map(|(s, _)| s))
        .transpose()?;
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
