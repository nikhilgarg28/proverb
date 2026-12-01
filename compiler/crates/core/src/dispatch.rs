//! Keep the existing interned checker for its original fragment. Extended
//! programs use the Rust checker compared directly with Lean. This boundary
//! is explicit so an old lowering never drops a new ownership operation.
use crate::syntax::*;

fn ty(t: &Ty) -> bool {
    match t {
        Ty::Int(_) | Ty::Bool | Ty::Unit | Ty::Named(_) | Ty::Perm(..) => true,
        Ty::Ptr(t) | Ty::Ref(_, _, t) => ty(t),
        _ => false,
    }
}
fn place(p: &Place) -> bool {
    matches!(p, Place::Loc(_) | Place::Field(..))
}
fn operand(o: &Operand) -> bool {
    match o {
        Operand::Copy(p) | Operand::Move(p) => place(p),
        Operand::Nat(_) | Operand::Bool(_) | Operand::Unit => true,
        _ => false,
    }
}
fn arg(a: &Arg) -> bool {
    match a {
        Arg::Val(o) => operand(o),
        Arg::Shr(p) => place(p),
        Arg::Mut(p) => matches!(p, Place::Loc(_)),
    }
}
fn rval(r: &RVal) -> bool {
    match r {
        RVal::Use(o) => operand(o),
        RVal::Prim(_, a, b) => operand(a) && operand(b),
        RVal::Call(_, args, _, _) => args.iter().all(arg),
        RVal::Struct(_, fs) => fs.iter().all(|(_, o)| operand(o)),
        RVal::Enum(_, _, os) => os.iter().all(operand),
        RVal::Deref(..) => true,
        _ => false,
    }
}
fn stmt(s: &Stmt) -> bool {
    match s {
        Stmt::Skip
        | Stmt::Step(..)
        | Stmt::Unpack(_)
        | Stmt::Pack(_)
        | Stmt::Brk(_)
        | Stmt::Cont(_)
        | Stmt::Abort
        | Stmt::End(_)
        | Stmt::Prove(_)
        | Stmt::Lend(..)
        | Stmt::Unlend(..) => true,
        Stmt::Block(ss) => ss.iter().all(stmt),
        Stmt::Var(_, t) => ty(t),
        Stmt::Assign(p, r) => place(p) && rval(r),
        Stmt::Take(_, p) | Stmt::Put(p, _) => place(p),
        Stmt::Ite(o, a, b) => operand(o) && stmt(a) && stmt(b),
        Stmt::CaseE(o, arms) => operand(o) && arms.iter().all(|a| stmt(&a.body)),
        Stmt::Loop(_, b) => stmt(b),
        Stmt::Ret(o, _) | Stmt::Assert(o) | Stmt::Store(_, o, _) => operand(o),
        _ => false,
    }
}
fn permission_state(f: &FnDecl) -> bool {
    f.needs.iter().any(|p| p.mode == Mode::Mut)
        || f.needs
            .iter()
            .map(|p| p.name.as_str())
            .chain(f.gives.iter().map(|(n, _)| n.as_str()))
            .any(|n| f.needs_p.iter().chain(&f.gives_p).any(|t| t.mentions(n)))
}
pub(crate) fn legacy(prog: &Program) -> bool {
    prog.scopes.is_empty()
        && prog.statics.is_empty()
        && prog.structs.iter().all(|d| {
            !d.linear
                && d.invariants.is_empty()
                && (d.copy || !d.plain)
                && d.fields.iter().all(|(_, t)| ty(t))
        })
        && prog
            .enums
            .iter()
            .all(|d| d.variants.iter().all(|(_, ts)| ts.iter().all(ty)))
        && prog.fns.iter().all(|f| {
            !permission_state(f)
                && f.lresults.is_empty()
                && f.ret_mode == Mode::Val
                && ty(&f.ret)
                && f.params.iter().chain(&f.needs).all(|p| ty(&p.ty))
                && f.gives.iter().all(|(_, t)| ty(t))
                && f.body.as_ref().is_none_or(stmt)
        })
}
