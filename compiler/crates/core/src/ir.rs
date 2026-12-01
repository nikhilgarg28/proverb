//! A function body with names as numbers and its terms in the function's
//! store: the form the checker walks.
//!
//! A body is a handful of arrays. A statement is a small value; whatever it
//! contains that has no fixed size (the statements of a block, the arms of
//! a case, arguments, names bound by a call) is a run in one of the arrays.
//! The arrays are cleared and reused from one function to the next, so
//! lowering a body allocates nothing once they have grown.

use crate::intern::{Name, Names, Scope};
use crate::store::{Store, TermId, TyId};
use crate::syntax::{Arg, LArg, Mode, Operand, Place, RVal, Stmt};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IPlace {
    Loc(Name),
    Field(Name, Name),
}

impl IPlace {
    pub fn root(self) -> Name {
        match self {
            IPlace::Loc(x) | IPlace::Field(x, _) => x,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum IOperand {
    Copy(IPlace),
    Move(IPlace),
    Nat(u64),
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
}

#[derive(Clone, Copy, Debug)]
pub enum IRVal {
    Use(IOperand),
    Prim(Name, IOperand, IOperand),
    Call {
        f: Name,
        args: Run,
        largs: Run,
        binds: Run,
    },
    Struct(Name, Run),
    Enum(Name, Name, Run),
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
pub enum IStmt {
    Skip,
    Block(Run),
    Var(Name, TyId),
    Assign(IPlace, IRVal),
    Step(Name, Run, Run),
    Take(Name, IPlace),
    Put(IPlace, Name),
    Unpack(Name),
    Pack(Name),
    Ite(IOperand, StmtId, StmtId),
    Case(IOperand, Run),
    Loop(Name, StmtId),
    Brk(Name),
    Cont(Name),
    Ret(IOperand, Run),
    Abort,
    End(Name),
    Prove(TermId),
    Assert(IOperand),
    /// reference, lent local, token, exclusive
    Lend(Name, Name, Name, bool),
    Unlend(Name, Name),
    Store(Name, IOperand, Name),
}

/// What lowering a body writes to.
pub struct Lower<'a, 'p> {
    pub names: &'a Names<'p>,
    pub scope: &'a mut Scope<'p>,
    pub store: &'a mut Store,
    pub lists: &'a mut Lists,
}

impl<'p> Lower<'_, 'p> {
    fn name(&mut self, s: &'p str) -> Name {
        self.scope.resolve(self.names, s)
    }

    fn place(&mut self, p: &'p Place) -> IPlace {
        match p {
            Place::Loc(x) => IPlace::Loc(self.name(x)),
            Place::Field(x, f) => IPlace::Field(self.name(x), self.name(f)),
            _ => unreachable!("extended place is dispatched before interned lowering"),
        }
    }

    fn operand(&mut self, o: &'p Operand) -> IOperand {
        match o {
            Operand::Copy(p) => IOperand::Copy(self.place(p)),
            Operand::Move(p) => IOperand::Move(self.place(p)),
            Operand::Nat(n) => IOperand::Nat(*n),
            Operand::Bool(b) => IOperand::Bool(*b),
            Operand::Unit => IOperand::Unit,
            _ => unreachable!("extended operand is dispatched before interned lowering"),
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

    fn rval(&mut self, r: &'p RVal) -> IRVal {
        match r {
            RVal::Use(o) => IRVal::Use(self.operand(o)),
            RVal::Prim(op, x, y) => IRVal::Prim(self.name(op), self.operand(x), self.operand(y)),
            RVal::Call(f, args, largs, binds) => IRVal::Call {
                f: self.name(f),
                args: self.args(args),
                largs: self.largs(largs),
                binds: self.names(binds),
            },
            RVal::Struct(n, fields) => {
                let n = self.name(n);
                let at = self.lists.fields.len() as u32;
                for (f, o) in fields {
                    let entry = (self.name(f), self.operand(o));
                    self.lists.fields.push(entry);
                }
                IRVal::Struct(
                    n,
                    Run {
                        at,
                        len: fields.len() as u32,
                    },
                )
            }
            RVal::Enum(n, v, ops) => {
                let (n, v) = (self.name(n), self.name(v));
                let at = self.lists.operands.len() as u32;
                for o in ops {
                    let o = self.operand(o);
                    self.lists.operands.push(o);
                }
                IRVal::Enum(
                    n,
                    v,
                    Run {
                        at,
                        len: ops.len() as u32,
                    },
                )
            }
            RVal::Deref(r, alive) => IRVal::Deref(self.name(r), self.name(alive)),
            _ => unreachable!("extended value is dispatched before interned lowering"),
        }
    }

    fn place_stmt(&mut self, s: &'p Stmt) -> StmtId {
        let s = self.stmt(s);
        self.lists.stmts.push(s);
        StmtId(self.lists.stmts.len() as u32 - 1)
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
            Stmt::Assign(p, r) => IStmt::Assign(self.place(p), self.rval(r)),
            Stmt::Step(g, largs, binds) => {
                IStmt::Step(self.name(g), self.largs(largs), self.names(binds))
            }
            Stmt::Take(k, p) => IStmt::Take(self.name(k), self.place(p)),
            Stmt::Put(p, k) => IStmt::Put(self.place(p), self.name(k)),
            Stmt::Unpack(x) => IStmt::Unpack(self.name(x)),
            Stmt::Pack(x) => IStmt::Pack(self.name(x)),
            Stmt::Ite(o, t, e) => {
                IStmt::Ite(self.operand(o), self.place_stmt(t), self.place_stmt(e))
            }
            Stmt::CaseE(o, arms) => {
                let o = self.operand(o);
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
                IStmt::Case(
                    o,
                    Run {
                        at,
                        len: arms.len() as u32,
                    },
                )
            }
            Stmt::Loop(l, b) => IStmt::Loop(self.name(l), self.place_stmt(b)),
            Stmt::Brk(l) => IStmt::Brk(self.name(l)),
            Stmt::Cont(l) => IStmt::Cont(self.name(l)),
            Stmt::Ret(o, gives) => IStmt::Ret(self.operand(o), self.names(gives)),
            Stmt::Abort => IStmt::Abort,
            Stmt::End(x) => IStmt::End(self.name(x)),
            Stmt::Prove(p) => {
                let (names, scope) = (self.names, &mut *self.scope);
                IStmt::Prove(self.store.lower_term(p, &mut |s| scope.resolve(names, s)))
            }
            Stmt::Assert(o) => IStmt::Assert(self.operand(o)),
            Stmt::Lend(r, x, alive, exclusive) => {
                IStmt::Lend(self.name(r), self.name(x), self.name(alive), *exclusive)
            }
            Stmt::Unlend(x, alive) => IStmt::Unlend(self.name(x), self.name(alive)),
            Stmt::Store(r, o, alive) => {
                IStmt::Store(self.name(r), self.operand(o), self.name(alive))
            }
            _ => unreachable!("extended statement is dispatched before interned lowering"),
        }
    }
}
