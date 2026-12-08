//! A function body with names as numbers and its terms in the function's
//! store: the form the checker walks.
//!
//! A body is a handful of arrays. A statement is a small value; whatever it
//! contains that has no fixed size (the statements of a block, the arms of
//! a case, arguments, names bound by a call) is a run in one of the arrays.
//! The arrays are cleared and reused from one function to the next, so
//! lowering a body allocates nothing once they have grown.

use crate::intern::{FxMap, Name, Names, Scope};
use crate::store::{Store, TermId, TyId, TyNode};
use crate::syntax::{Arg, CaseAccess, Ix, LArg, Mode, Operand, Place, RVal, Root, Stmt};

/// What an element or range place is taken from.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IRoot {
    Loc(Name),
    Stat(Name),
}

/// An index in an element or range place: a local, or a literal.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IIx {
    Loc(Name),
    Lit(u64),
}

/// An element place `r[lo]`, or with `hi`, a range place `r[lo..hi]`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Part {
    pub root: IRoot,
    pub lo: IIx,
    pub hi: Option<IIx>,
}

/// An element or range place in `Lists`. Equal places have equal ids.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PartId(u32);

impl PartId {
    pub fn index(self) -> u32 {
        self.0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IPlace {
    Loc(Name),
    Field(Name, Name),
    Stat(Name),
    Part(PartId),
}

#[derive(Clone, Copy, Debug)]
pub enum IOperand {
    UnpreparedGeneric,
    Copy(IPlace),
    Move(IPlace),
    Nat(u64),
    /// an integer literal of a resolved type: its term and type
    Int(TermId, TyId),
    /// an integer literal that is not one: `true` if it is not written in
    /// canonical form or has no such width, `false` if it is out of range
    BadInt(bool),
    InvalidChar,
    FnAddr(Name),
    Bool(bool),
    Unit,
}

#[derive(Clone, Copy, Debug)]
pub enum IArg {
    Val(IOperand),
    Shr(IPlace),
    Mut(IPlace),
}

/// A run of entries in one of the arrays of `Lists`.
#[derive(Clone, Copy, Debug)]
pub struct Run {
    at: u32,
    len: u32,
}

/// One statement in `Lists`.
#[derive(Clone, Copy, Debug)]
pub struct StmtId(u32);

#[derive(Default)]
pub struct Lists {
    stmts: Vec<IStmt>,
    arms: Vec<IArm>,
    /// statements and arms lowered but not yet placed: those of a block or
    /// case are placed together once the last is lowered
    pending: Vec<IStmt>,
    pending_arms: Vec<IArm>,
    args: Vec<IArg>,
    largs: Vec<(Name, Mode)>,
    names: Vec<Name>,
    fields: Vec<(Name, IOperand)>,
    operands: Vec<IOperand>,
    parts: Vec<Part>,
    part_ids: FxMap<Part, u32>,
}

fn run<T>(all: &[T], r: Run) -> &[T] {
    &all[r.at as usize..(r.at + r.len) as usize]
}

impl Lists {
    pub fn clear(&mut self) {
        self.stmts.clear();
        self.arms.clear();
        self.pending.clear();
        self.pending_arms.clear();
        self.args.clear();
        self.largs.clear();
        self.names.clear();
        self.fields.clear();
        self.operands.clear();
        self.parts.clear();
        self.part_ids.clear();
    }
    pub fn stmts(&self, r: Run) -> &[IStmt] {
        run(&self.stmts, r)
    }
    pub fn stmt(&self, s: StmtId) -> &IStmt {
        &self.stmts[s.0 as usize]
    }
    pub fn arms(&self, r: Run) -> &[IArm] {
        run(&self.arms, r)
    }
    pub fn args(&self, r: Run) -> &[IArg] {
        run(&self.args, r)
    }
    pub fn largs(&self, r: Run) -> &[(Name, Mode)] {
        run(&self.largs, r)
    }
    pub fn names(&self, r: Run) -> &[Name] {
        run(&self.names, r)
    }
    pub fn fields(&self, r: Run) -> &[(Name, IOperand)] {
        run(&self.fields, r)
    }
    pub fn operands(&self, r: Run) -> &[IOperand] {
        run(&self.operands, r)
    }
    #[inline]
    pub fn part(&self, p: PartId) -> Part {
        self.parts[p.0 as usize]
    }

    /// What a place is in: a local, or a static.
    #[inline]
    pub fn root(&self, p: IPlace) -> IRoot {
        match p {
            IPlace::Loc(x) | IPlace::Field(x, _) => IRoot::Loc(x),
            IPlace::Stat(x) => IRoot::Stat(x),
            IPlace::Part(i) => self.part(i).root,
        }
    }

    /// The local a place is in, if it is in one.
    #[inline]
    pub fn local_root(&self, p: IPlace) -> Option<Name> {
        match self.root(p) {
            IRoot::Loc(x) => Some(x),
            IRoot::Stat(_) => None,
        }
    }

    fn intern_part(&mut self, p: Part) -> PartId {
        if let Some(&i) = self.part_ids.get(&p) {
            return PartId(i);
        }
        let i = self.parts.len() as u32;
        self.parts.push(p);
        self.part_ids.insert(p, i);
        PartId(i)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum IRVal {
    UnpreparedGeneric,
    Use(IOperand),
    Prim(Name, IOperand, IOperand),
    Unary(crate::UnaryOp, IOperand),
    Call {
        f: Name,
        args: Run,
        largs: Run,
        binds: Run,
        typed_tokens: bool,
    },
    Struct(TyId, Run),
    Enum(TyId, Name, Run),
    Array(Run),
    EmptyArray(TyId),
    ArrayRepeat(IOperand, u64),
    Len(IPlace),
    CallPtr(IOperand, Run),
    /// read through a reference; the second name is the lifetime's token
    Deref(Name, Name),
}

#[derive(Clone, Copy, Debug)]
pub struct IArm {
    pub variant: Name,
    pub binds: Run,
    pub body: IStmt,
}

#[derive(Clone, Copy, Debug)]
pub enum ICaseInput {
    Value(IOperand),
    Place(CaseAccess, IPlace),
}

#[derive(Clone, Copy, Debug)]
pub enum IStmt {
    UnpreparedInstance,
    Skip,
    TokenSnapshot(Name, TyId),
    /// Optional frontend policy wrapper. Never produced from serialized core.
    SourceScope(u32, StmtId),
    SourceLocation(u32, StmtId),
    Block(Run),
    Var(Name, TyId),
    Assign(IPlace, IRVal),
    Step(Name, Run, Run),
    Take(Name, IPlace),
    Put(IPlace, Name),
    Unpack(Name),
    Destruct(Name),
    Pack(Name),
    Ite(IOperand, StmtId, StmtId),
    LogicalIf(StmtId, StmtId),
    Case(ICaseInput, Run),
    Loop(Name, StmtId),
    Brk(Name),
    Cont(Name),
    Ret(IOperand, Run),
    ReturnPlace(IPlace, Run),
    EliminateFalse,
    Abort,
    End(Name),
    Drop(IPlace),
    /// `prove p`, and `let h := p`: the name is not used
    Prove(TermId),
    Assert(IOperand),
    /// reference, lent local, token, exclusive
    Lend(Name, Name, Name, bool),
    Unlend(Name, Name),
    Store(Name, IOperand, Name),
    Hold(Name, Mode, IPlace),
    HoldCall {
        x: Name,
        f: Name,
        args: Run,
        largs: Run,
        binds: Run,
    },
    Release(Name),
    Enter {
        v: Name,
        f: Name,
        x: Name,
        binds: Run,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ResourceChecks {
    Absent,
    Ledger,
    Specialized,
}

/// What lowering a body writes to.
pub struct Lower<'a, 'p> {
    pub names: &'a Names<'p>,
    pub scope: &'a mut Scope<'p>,
    pub store: &'a mut Store,
    pub lists: &'a mut Lists,
    pub(crate) resource_checks: ResourceChecks,
    pub(crate) unchecked_token_steps: bool,
    pub(crate) typed_token_returns: bool,
}

impl<'p> Lower<'_, 'p> {
    pub(crate) fn source_stmt(&mut self, code: &'p crate::source_fact_scope::Code) -> IStmt {
        use crate::source_fact_scope::Code;
        let placed = |this: &mut Self, code| {
            let stmt = this.source_stmt(code);
            this.lists.stmts.push(stmt);
            StmtId(this.lists.stmts.len() as u32 - 1)
        };
        match code {
            Code::Leaf(stmt) => self.stmt(stmt),
            Code::Scope(id, body) => IStmt::SourceScope(*id, placed(self, body)),
            Code::Located(id, body) => IStmt::SourceLocation(*id, placed(self, body)),
            Code::Block(code) => {
                let base = self.lists.pending.len();
                for child in code {
                    let stmt = self.source_stmt(child);
                    self.lists.pending.push(stmt);
                }
                let at = self.lists.stmts.len() as u32;
                self.lists.stmts.extend(self.lists.pending.drain(base..));
                IStmt::Block(Run {
                    at,
                    len: code.len() as u32,
                })
            }
            Code::Ite(o, a, b) => {
                let o = self.operand(o);
                IStmt::Ite(o, placed(self, a), placed(self, b))
            }
            Code::Loop(label, body) => {
                let label = self.name(label);
                IStmt::Loop(label, placed(self, body))
            }
            Code::Case(o, arms) => {
                IStmt::Case(ICaseInput::Value(self.operand(o)), self.source_arms(arms))
            }
            Code::CasePlace(m, p, arms) => {
                IStmt::Case(ICaseInput::Place(*m, self.place(p)), self.source_arms(arms))
            }
        }
    }
    fn source_arms(&mut self, arms: &'p [crate::source_fact_scope::Case]) -> Run {
        let base = self.lists.pending_arms.len();
        for arm in arms {
            let arm = IArm {
                variant: self.name(&arm.variant),
                binds: self.names(&arm.binds),
                body: self.source_stmt(&arm.body),
            };
            self.lists.pending_arms.push(arm);
        }
        let at = self.lists.arms.len() as u32;
        self.lists
            .arms
            .extend(self.lists.pending_arms.drain(base..));
        Run {
            at,
            len: arms.len() as u32,
        }
    }

    fn name(&mut self, s: &'p str) -> Name {
        self.scope.resolve(self.names, s)
    }

    fn ix(&mut self, i: &'p Ix) -> IIx {
        match i {
            Ix::Loc(x) => IIx::Loc(self.name(x)),
            Ix::Lit(n) => IIx::Lit(*n),
        }
    }

    fn root(&mut self, r: &'p Root) -> IRoot {
        match r {
            Root::Loc(x) => IRoot::Loc(self.name(x)),
            Root::Stat(x) => IRoot::Stat(self.name(x)),
        }
    }

    #[inline]
    fn place(&mut self, p: &'p Place) -> IPlace {
        match p {
            Place::Loc(x) => IPlace::Loc(self.name(x)),
            Place::Field(x, f) => IPlace::Field(self.name(x), self.name(f)),
            _ => self.other_place(p),
        }
    }

    #[inline(never)]
    fn other_place(&mut self, p: &'p Place) -> IPlace {
        match p {
            Place::Loc(_) | Place::Field(..) => unreachable!("lowered by `place`"),
            Place::Stat(x) => IPlace::Stat(self.name(x)),
            Place::Elem(r, i) => {
                let part = Part {
                    root: self.root(r),
                    lo: self.ix(i),
                    hi: None,
                };
                IPlace::Part(self.lists.intern_part(part))
            }
            Place::Range(r, lo, hi) => {
                let part = Part {
                    root: self.root(r),
                    lo: self.ix(lo),
                    hi: Some(self.ix(hi)),
                };
                IPlace::Part(self.lists.intern_part(part))
            }
        }
    }

    /// An integer literal of a resolved type, checked here: whether it is
    /// one is known before the body is checked.
    fn integer(&mut self, w: u32, signed: bool, value: &str) -> IOperand {
        let Some(n) = crate::IntegerValue::parse(value, signed) else {
            return IOperand::BadInt(true);
        };
        if !matches!(w, 8 | 16 | 32 | 64 | 128) || value != n.to_string() {
            return IOperand::BadInt(true);
        }
        if !n.fits(w, signed) {
            return IOperand::BadInt(false);
        }
        let t = match n {
            crate::IntegerValue::Signed(n) => self.store.integer_term(n),
            crate::IntegerValue::Unsigned(n) => self.store.unsigned_term(n),
        };
        let ty = self.store.ty(if signed {
            TyNode::SInt(w)
        } else {
            TyNode::Int(w)
        });
        IOperand::Int(t, ty)
    }

    fn operand(&mut self, o: &'p Operand) -> IOperand {
        match o {
            Operand::FnInstance(_) => IOperand::UnpreparedGeneric,
            Operand::Copy(p) => IOperand::Copy(self.place(p)),
            Operand::Move(p) => IOperand::Move(self.place(p)),
            Operand::Nat(n) => IOperand::Nat(*n),
            Operand::Integer(w, signed, value) => self.integer(*w, *signed, value),
            Operand::TargetInteger(w, signed, value) => {
                if !matches!(w, 32 | 64) {
                    return IOperand::BadInt(true);
                }
                match self.integer(*w, *signed, value) {
                    IOperand::Int(t, _) => {
                        IOperand::Int(t, self.store.ty(TyNode::TargetInt(*w, *signed)))
                    }
                    invalid => invalid,
                }
            }
            Operand::FnAddr(f) => IOperand::FnAddr(self.name(f)),
            Operand::Char(n) => {
                if char::from_u32(*n).is_none() {
                    IOperand::InvalidChar
                } else {
                    IOperand::Int(self.store.nat(u64::from(*n)), self.store.ty(TyNode::Char))
                }
            }
            Operand::Bool(b) => IOperand::Bool(*b),
            Operand::Unit => IOperand::Unit,
        }
    }

    fn names(&mut self, xs: &'p [String]) -> Run {
        let at = self.lists.names.len() as u32;
        for x in xs {
            let n = self.name(x);
            self.lists.names.push(n);
        }
        Run {
            at,
            len: xs.len() as u32,
        }
    }

    fn args(&mut self, xs: &'p [Arg]) -> Run {
        // lowering an operand or place writes only to `parts`
        let at = self.lists.args.len() as u32;
        for x in xs {
            let a = match x {
                Arg::Val(o) => IArg::Val(self.operand(o)),
                Arg::Shr(p) => IArg::Shr(self.place(p)),
                Arg::Mut(p) => IArg::Mut(self.place(p)),
            };
            self.lists.args.push(a);
        }
        Run {
            at,
            len: xs.len() as u32,
        }
    }

    fn largs(&mut self, xs: &'p [LArg]) -> Run {
        let at = self.lists.largs.len() as u32;
        for x in xs {
            let a = match x {
                LArg::Own(k) => (self.name(k), Mode::Val),
                LArg::Shr(k) => (self.name(k), Mode::Shr),
                LArg::Mut(k) => (self.name(k), Mode::Mut),
            };
            self.lists.largs.push(a);
        }
        Run {
            at,
            len: xs.len() as u32,
        }
    }

    fn operands(&mut self, os: &'p [Operand]) -> Run {
        let at = self.lists.operands.len() as u32;
        for o in os {
            let o = self.operand(o);
            self.lists.operands.push(o);
        }
        Run {
            at,
            len: os.len() as u32,
        }
    }

    fn struct_value(&mut self, ty: TyId, fields: &'p [(String, Operand)]) -> IRVal {
        let at = self.lists.fields.len() as u32;
        for (f, o) in fields {
            let entry = (self.name(f), self.operand(o));
            self.lists.fields.push(entry);
        }
        IRVal::Struct(
            ty,
            Run {
                at,
                len: fields.len() as u32,
            },
        )
    }

    fn ty(&mut self, t: &'p crate::Ty) -> TyId {
        let (scope, names) = (&mut self.scope, &mut self.names);
        self.store.lower_ty(t, &mut |s| scope.resolve(names, s))
    }

    fn rval(&mut self, r: &'p RVal) -> IRVal {
        match r {
            RVal::Construct(t @ crate::Ty::Indexed(..), fields) => {
                let t = self.ty(t);
                self.struct_value(t, fields)
            }
            RVal::Variant(t @ crate::Ty::Indexed(..), v, operands) => {
                let t = self.ty(t);
                IRVal::Enum(t, self.name(v), self.operands(operands))
            }
            RVal::Instance(..) | RVal::Construct(..) | RVal::Variant(..) => {
                IRVal::UnpreparedGeneric
            }
            RVal::Use(o) => IRVal::Use(self.operand(o)),
            RVal::Unary(op, o) => IRVal::Unary(*op, self.operand(o)),
            RVal::Prim(op, x, y) => IRVal::Prim(self.name(op), self.operand(x), self.operand(y)),
            RVal::Call(f, args, largs, binds) => IRVal::Call {
                f: self.name(f),
                args: self.args(args),
                largs: self.largs(largs),
                binds: self.names(binds),
                typed_tokens: false,
            },
            RVal::Struct(n, fields) => {
                let n = self.name(n);
                let t = self.store.ty(crate::store::TyNode::Named(n));
                self.struct_value(t, fields)
            }
            RVal::Enum(n, v, ops) => {
                let (n, v) = (self.name(n), self.name(v));
                let t = self.store.ty(crate::store::TyNode::Named(n));
                IRVal::Enum(t, v, self.operands(ops))
            }
            RVal::Array(os) => IRVal::Array(self.operands(os)),
            RVal::EmptyArray(t) => IRVal::EmptyArray(self.ty(t)),
            RVal::ArrayRepeat(o, n) => IRVal::ArrayRepeat(self.operand(o), *n),
            RVal::Len(p) => IRVal::Len(self.place(p)),
            RVal::CallPtr(o, args) => {
                let o = self.operand(o);
                IRVal::CallPtr(o, self.args(args))
            }
            RVal::Deref(r, alive) => IRVal::Deref(self.name(r), self.name(alive)),
        }
    }

    fn place_stmt(&mut self, s: &'p Stmt) -> StmtId {
        let s = self.stmt(s);
        self.lists.stmts.push(s);
        StmtId(self.lists.stmts.len() as u32 - 1)
    }

    fn case_arms(&mut self, arms: &'p [crate::syntax::Arm]) -> Run {
        let base = self.lists.pending_arms.len();
        for a in arms {
            let arm = IArm {
                variant: self.name(&a.variant),
                binds: self.names(&a.binds),
                body: self.stmt(&a.body),
            };
            self.lists.pending_arms.push(arm);
        }
        let at = self.lists.arms.len() as u32;
        let lists = &mut *self.lists;
        lists.arms.extend(lists.pending_arms.drain(base..));
        Run {
            at,
            len: arms.len() as u32,
        }
    }

    pub fn stmt(&mut self, s: &'p Stmt) -> IStmt {
        match s {
            Stmt::Skip => IStmt::Skip,
            Stmt::Block(ss) => {
                let base = self.lists.pending.len();
                for s in ss {
                    let s = self.stmt(s);
                    self.lists.pending.push(s);
                }
                let at = self.lists.stmts.len() as u32;
                let lists = &mut *self.lists;
                lists.stmts.extend(lists.pending.drain(base..));
                IStmt::Block(Run {
                    at,
                    len: ss.len() as u32,
                })
            }
            Stmt::Var(x, t) => {
                let x = self.name(x);
                let (names, scope) = (self.names, &mut *self.scope);
                IStmt::Var(x, self.store.lower_ty(t, &mut |s| scope.resolve(names, s)))
            }
            Stmt::Assign(p, r) => {
                let p = self.place(p);
                IStmt::Assign(p, self.rval(r))
            }
            Stmt::Step(g, largs, binds) => {
                IStmt::Step(self.name(g), self.largs(largs), self.names(binds))
            }
            Stmt::TokenStep(step) => {
                self.unchecked_token_steps |= match self.resource_checks {
                    ResourceChecks::Absent => true,
                    ResourceChecks::Ledger => false,
                    ResourceChecks::Specialized => {
                        step.exported_proof().is_none()
                            && step.required_proof().is_none()
                            && !matches!(
                                step.as_ref(),
                                crate::TokenStep::CaptureSnapshot(..)
                                    | crate::TokenStep::ExportValue(..)
                            )
                    }
                };
                match step.as_ref() {
                    crate::TokenStep::Return(..) => IStmt::Ret(IOperand::Unit, self.names(&[])),
                    crate::TokenStep::RuntimeReturn(value, ..) => {
                        IStmt::Ret(self.operand(value), self.names(&[]))
                    }
                    crate::TokenStep::RuntimeCall(destination, name, args, ..) => IStmt::Assign(
                        self.place(destination),
                        IRVal::Call {
                            f: self.name(name),
                            args: self.args(args),
                            largs: self.largs(&[]),
                            binds: self.names(&[]),
                            typed_tokens: true,
                        },
                    ),
                    crate::TokenStep::RuntimeCallInstance(destination, ..) => {
                        IStmt::Assign(self.place(destination), IRVal::UnpreparedGeneric)
                    }
                    crate::TokenStep::Snapshot(name, ty)
                    | crate::TokenStep::CaptureSnapshot(name, ty, _) => {
                        let name = self.name(name);
                        let (names, scope) = (self.names, &mut *self.scope);
                        let ty = self.store.lower_ty(ty, &mut |s| scope.resolve(names, s));
                        IStmt::TokenSnapshot(name, ty)
                    }
                    _ => IStmt::Skip,
                }
            }
            Stmt::Take(k, p) => IStmt::Take(self.name(k), self.place(p)),
            Stmt::Put(p, k) => IStmt::Put(self.place(p), self.name(k)),
            Stmt::Unpack(x) => IStmt::Unpack(self.name(x)),
            Stmt::Destruct(x) => IStmt::Destruct(self.name(x)),
            Stmt::Pack(x) => IStmt::Pack(self.name(x)),
            Stmt::Ite(o, t, e) => {
                let o = self.operand(o);
                IStmt::Ite(o, self.place_stmt(t), self.place_stmt(e))
            }
            Stmt::LogicalIf(_, yes, no) => {
                IStmt::LogicalIf(self.place_stmt(yes), self.place_stmt(no))
            }
            Stmt::CaseE(o, arms) => {
                IStmt::Case(ICaseInput::Value(self.operand(o)), self.case_arms(arms))
            }
            Stmt::CasePlace(mode, p, arms) => IStmt::Case(
                ICaseInput::Place(*mode, self.place(p)),
                self.case_arms(arms),
            ),
            Stmt::Loop(l, b) => IStmt::Loop(self.name(l), self.place_stmt(b)),
            Stmt::Brk(l) => IStmt::Brk(self.name(l)),
            Stmt::Cont(l) => IStmt::Cont(self.name(l)),
            Stmt::Ret(o, gives) => {
                let o = self.operand(o);
                let gives = if self.typed_token_returns {
                    &[]
                } else {
                    gives.as_slice()
                };
                IStmt::Ret(o, self.names(gives))
            }
            Stmt::ReturnPlace(p, gives) => IStmt::ReturnPlace(self.place(p), self.names(gives)),
            Stmt::EliminateFalse => IStmt::EliminateFalse,
            Stmt::Abort => IStmt::Abort,
            Stmt::End(x) => IStmt::End(self.name(x)),
            Stmt::Drop(p) => IStmt::Drop(self.place(p)),
            Stmt::Prove(p) | Stmt::Let(_, p) => {
                let (names, scope) = (self.names, &mut *self.scope);
                IStmt::Prove(self.store.lower_term(p, &mut |s| scope.resolve(names, s)))
            }
            Stmt::Assert(o) => IStmt::Assert(self.operand(o)),
            Stmt::Lend(r, x, alive, exclusive) => {
                IStmt::Lend(self.name(r), self.name(x), self.name(alive), *exclusive)
            }
            Stmt::Unlend(x, alive) => IStmt::Unlend(self.name(x), self.name(alive)),
            Stmt::Store(r, o, alive) => {
                let r = self.name(r);
                let o = self.operand(o);
                IStmt::Store(r, o, self.name(alive))
            }
            Stmt::Hold(x, m, p) => {
                let x = self.name(x);
                IStmt::Hold(x, *m, self.place(p))
            }
            Stmt::HoldCall(x, f, args, largs, binds) => IStmt::HoldCall {
                x: self.name(x),
                f: self.name(f),
                args: self.args(args),
                largs: self.largs(largs),
                binds: self.names(binds),
            },
            Stmt::Release(x) => IStmt::Release(self.name(x)),
            Stmt::Enter(v, f, x, binds) => IStmt::Enter {
                v: self.name(v),
                f: self.name(f),
                x: self.name(x),
                binds: self.names(binds),
            },
            Stmt::EnterInstance(..) | Stmt::HoldCallInstance(..) | Stmt::StepInstance(..) => {
                IStmt::UnpreparedInstance
            }
        }
    }
}
