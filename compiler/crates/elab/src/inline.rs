//! The code of a macro use, placed in the core (RFC 0006,
//! `macro.use.expansion`).
//!
//! A use the macro's summary speaks for is checked by the front end as a
//! call of the macro's definition check, with one argument for each place
//! the template places one, in that order. Its meaning is the expansion:
//! the template's code, with each argument evaluated where the template
//! places it. This pass makes that from the core of the definition check
//! and the core of each argument, as `Proverb.Macro.expandT` does in the
//! Lean model: the template's own names are renamed for this use, and
//! before the statement that first reads the parameter of a placement come
//! the argument's statements and a local holding its value. The core
//! checker checks the result as it checks any other code.

use proverb_core::{Arg, Arm, FnDecl, Ix, LArg, Operand, Place, RVal, Root, Stmt, Term};
use std::collections::{HashMap, HashSet};

/// An argument of a use, as lowered: its statements and its value.
pub type Captured = (Vec<Stmt>, Operand);

/// A use of a macro, as lowered: its arguments, and for a generic macro the
/// core of its definition check at the use's types.
#[derive(Clone)]
pub struct Use {
    pub args: Vec<Captured>,
    pub instance: Option<FnDecl>,
}

/// The separator in the name of a call that stands for a use: the
/// definition check's core name, then the number of the use's arguments in
/// the function's table.
pub const USE: char = '#';

struct Ren<'a> {
    own: &'a HashSet<String>,
    suffix: &'a str,
}

impl Ren<'_> {
    fn n(&self, x: &str) -> String {
        if self.own.contains(x) {
            format!("{x}{}", self.suffix)
        } else {
            x.to_string()
        }
    }
    fn ix(&self, i: &Ix) -> Ix {
        match i {
            Ix::Loc(x) => Ix::Loc(self.n(x)),
            i => i.clone(),
        }
    }
    fn root(&self, r: &Root) -> Root {
        match r {
            Root::Loc(x) => Root::Loc(self.n(x)),
            r => r.clone(),
        }
    }
    fn place(&self, p: &Place) -> Place {
        match p {
            Place::Loc(x) => Place::Loc(self.n(x)),
            Place::Field(x, f) => Place::Field(self.n(x), f.clone()),
            Place::Elem(r, i) => Place::Elem(self.root(r), self.ix(i)),
            Place::Range(r, a, b) => Place::Range(self.root(r), self.ix(a), self.ix(b)),
            p => p.clone(),
        }
    }
    fn op(&self, o: &Operand) -> Operand {
        match o {
            Operand::Copy(p) => Operand::Copy(self.place(p)),
            Operand::Move(p) => Operand::Move(self.place(p)),
            o => o.clone(),
        }
    }
    fn arg(&self, a: &Arg) -> Arg {
        match a {
            Arg::Val(o) => Arg::Val(self.op(o)),
            Arg::Shr(p) => Arg::Shr(self.place(p)),
            Arg::Mut(p) => Arg::Mut(self.place(p)),
        }
    }
    fn larg(&self, a: &LArg) -> LArg {
        match a {
            LArg::Own(k) => LArg::Own(self.n(k)),
            LArg::Shr(k) => LArg::Shr(self.n(k)),
            LArg::Mut(k) => LArg::Mut(self.n(k)),
        }
    }
    fn names(&self, xs: &[String]) -> Vec<String> {
        xs.iter().map(|x| self.n(x)).collect()
    }
    fn term(&self, t: &Term) -> Term {
        match t {
            Term::Var(x) => Term::Var(self.n(x)),
            Term::App(a, b) => Term::App(Box::new(self.term(a)), Box::new(self.term(b))),
            t => t.clone(),
        }
    }
    fn rval(&self, r: &RVal) -> RVal {
        let args = |v: &[Arg]| v.iter().map(|a| self.arg(a)).collect::<Vec<_>>();
        let largs = |v: &[LArg]| v.iter().map(|a| self.larg(a)).collect::<Vec<_>>();
        let ops = |v: &[Operand]| v.iter().map(|o| self.op(o)).collect::<Vec<_>>();
        let fields = |v: &[(String, Operand)]| {
            v.iter()
                .map(|(n, o)| (n.clone(), self.op(o)))
                .collect::<Vec<_>>()
        };
        match r {
            RVal::Use(o) => RVal::Use(self.op(o)),
            RVal::Prim(n, a, b) => RVal::Prim(n.clone(), self.op(a), self.op(b)),
            RVal::Unary(u, o) => RVal::Unary(*u, self.op(o)),
            RVal::EmptyArray(t) => RVal::EmptyArray(t.clone()),
            RVal::ArrayRepeat(o, n) => RVal::ArrayRepeat(self.op(o), *n),
            RVal::Call(f, a, l, b) => RVal::Call(f.clone(), args(a), largs(l), self.names(b)),
            RVal::Instance(t, a, l, b) => {
                RVal::Instance(t.clone(), args(a), largs(l), self.names(b))
            }
            RVal::Construct(t, f) => RVal::Construct(t.clone(), fields(f)),
            RVal::Variant(t, v, o) => RVal::Variant(t.clone(), v.clone(), ops(o)),
            RVal::Struct(n, f) => RVal::Struct(n.clone(), fields(f)),
            RVal::Enum(n, v, o) => RVal::Enum(n.clone(), v.clone(), ops(o)),
            RVal::Array(o) => RVal::Array(ops(o)),
            RVal::Len(p) => RVal::Len(self.place(p)),
            RVal::CallPtr(o, a) => RVal::CallPtr(self.op(o), args(a)),
            RVal::Deref(r, k) => RVal::Deref(self.n(r), self.n(k)),
        }
    }
    fn stmt(&self, s: &Stmt) -> Stmt {
        match s {
            Stmt::Skip => Stmt::Skip,
            Stmt::Block(v) => Stmt::Block(v.iter().map(|s| self.stmt(s)).collect()),
            Stmt::Var(x, t) => Stmt::Var(self.n(x), t.clone()),
            Stmt::Assign(p, r) => Stmt::Assign(self.place(p), self.rval(r)),
            Stmt::Step(g, l, b) => Stmt::Step(
                g.clone(),
                l.iter().map(|a| self.larg(a)).collect(),
                self.names(b),
            ),
            Stmt::Take(k, p) => Stmt::Take(self.n(k), self.place(p)),
            Stmt::Put(p, k) => Stmt::Put(self.place(p), self.n(k)),
            Stmt::Unpack(x) => Stmt::Unpack(self.n(x)),
            Stmt::Destruct(x) => Stmt::Destruct(self.n(x)),
            Stmt::Pack(x) => Stmt::Pack(self.n(x)),
            Stmt::Ite(o, a, b) => {
                Stmt::Ite(self.op(o), Box::new(self.stmt(a)), Box::new(self.stmt(b)))
            }
            Stmt::CaseE(o, arms) => Stmt::CaseE(
                self.op(o),
                arms.iter()
                    .map(|a| Arm {
                        variant: a.variant.clone(),
                        binds: self.names(&a.binds),
                        body: self.stmt(&a.body),
                    })
                    .collect(),
            ),
            Stmt::CasePlace(m, p, arms) => Stmt::CasePlace(
                *m,
                self.place(p),
                arms.iter()
                    .map(|a| Arm {
                        variant: a.variant.clone(),
                        binds: self.names(&a.binds),
                        body: self.stmt(&a.body),
                    })
                    .collect(),
            ),
            Stmt::ReturnPlace(p, g) => Stmt::ReturnPlace(self.place(p), self.names(g)),
            Stmt::EliminateFalse => Stmt::EliminateFalse,
            Stmt::HoldCallInstance(x, t, a, l, b) => Stmt::HoldCallInstance(
                self.n(x),
                t.clone(),
                a.iter().map(|a| self.arg(a)).collect(),
                l.iter().map(|a| self.larg(a)).collect(),
                self.names(b),
            ),
            Stmt::EnterInstance(v, f, g, x, b) => Stmt::EnterInstance(
                self.n(v),
                f.clone(),
                g.clone(),
                self.n(x),
                self.names(b),
            ),
            Stmt::Loop(l, b) => Stmt::Loop(self.n(l), Box::new(self.stmt(b))),
            Stmt::Brk(l) => Stmt::Brk(self.n(l)),
            Stmt::Cont(l) => Stmt::Cont(self.n(l)),
            Stmt::Ret(o, g) => Stmt::Ret(self.op(o), self.names(g)),
            Stmt::Abort => Stmt::Abort,
            Stmt::End(x) => Stmt::End(self.n(x)),
            Stmt::Drop(p) => Stmt::Drop(self.place(p)),
            Stmt::Prove(t) => Stmt::Prove(self.term(t)),
            Stmt::Assert(o) => Stmt::Assert(self.op(o)),
            Stmt::Lend(r, x, k, e) => Stmt::Lend(self.n(r), self.n(x), self.n(k), *e),
            Stmt::Unlend(r, x) => Stmt::Unlend(self.n(r), self.n(x)),
            Stmt::Store(r, o, k) => Stmt::Store(self.n(r), self.op(o), self.n(k)),
            Stmt::Let(h, t) => Stmt::Let(self.n(h), self.term(t)),
            Stmt::Hold(x, m, p) => Stmt::Hold(self.n(x), *m, self.place(p)),
            Stmt::HoldCall(x, f, a, l, b) => Stmt::HoldCall(
                self.n(x),
                f.clone(),
                a.iter().map(|a| self.arg(a)).collect(),
                l.iter().map(|a| self.larg(a)).collect(),
                self.names(b),
            ),
            Stmt::Release(x) => Stmt::Release(self.n(x)),
            Stmt::Enter(v, f, x, b) => Stmt::Enter(self.n(v), f.clone(), self.n(x), self.names(b)),
        }
    }
}

/// The names a statement declares: locals, permission variables, labels,
/// proofs and holds.
fn declared(s: &Stmt, out: &mut HashSet<String>) {
    match s {
        Stmt::Block(v) => v.iter().for_each(|s| declared(s, out)),
        Stmt::Var(x, _) | Stmt::Let(x, _) | Stmt::Hold(x, _, _) => {
            out.insert(x.clone());
        }
        Stmt::Assign(_, RVal::Call(_, _, _, b) | RVal::Instance(_, _, _, b))
        | Stmt::Step(_, _, b) => {
            out.extend(b.iter().cloned());
        }
        Stmt::Take(k, _) => {
            out.insert(k.clone());
        }
        Stmt::Ite(_, a, b) => {
            declared(a, out);
            declared(b, out);
        }
        Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
            for a in arms {
                out.extend(a.binds.iter().cloned());
                declared(&a.body, out);
            }
        }
        Stmt::Loop(l, b) => {
            out.insert(l.clone());
            declared(b, out);
        }
        Stmt::HoldCall(x, _, _, _, b)
        | Stmt::HoldCallInstance(x, _, _, _, b)
        | Stmt::Enter(x, _, _, b)
        | Stmt::EnterInstance(x, _, _, _, b) => {
            out.insert(x.clone());
            out.extend(b.iter().cloned());
        }
        Stmt::Lend(r, _, k, _) => {
            out.insert(r.clone());
            out.insert(k.clone());
        }
        _ => {}
    }
}

/// Whether a statement, not counting the statements inside it, reads the
/// local `x`.
fn reads_here(s: &Stmt, x: &str) -> bool {
    let place = |p: &Place| p.root() == x;
    let op = |o: &Operand| matches!(o, Operand::Copy(p) | Operand::Move(p) if place(p));
    let arg = |a: &Arg| match a {
        Arg::Val(o) => op(o),
        Arg::Shr(p) | Arg::Mut(p) => place(p),
    };
    let rval = |r: &RVal| match r {
        RVal::Use(o) => op(o),
        RVal::Prim(_, a, b) => op(a) || op(b),
        RVal::Unary(_, o) | RVal::ArrayRepeat(o, _) => op(o),
        RVal::EmptyArray(_) => false,
        RVal::Call(_, a, _, _) | RVal::Instance(_, a, _, _) | RVal::CallPtr(_, a) => {
            a.iter().any(arg)
        }
        RVal::Construct(_, f) | RVal::Struct(_, f) => f.iter().any(|(_, o)| op(o)),
        RVal::Variant(_, _, o) | RVal::Enum(_, _, o) | RVal::Array(o) => o.iter().any(op),
        RVal::Len(p) => place(p),
        RVal::Deref(..) => false,
    };
    match s {
        Stmt::Assign(p, r) => place(p) && !matches!(p, Place::Loc(_)) || rval(r),
        Stmt::Ite(o, _, _) | Stmt::CaseE(o, _) | Stmt::Assert(o) | Stmt::Ret(o, _) => op(o),
        Stmt::Store(_, o, _) => op(o),
        Stmt::Hold(_, _, p) | Stmt::Drop(p) | Stmt::Take(_, p) | Stmt::Put(p, _) => place(p),
        Stmt::HoldCall(_, _, a, _, _) | Stmt::HoldCallInstance(_, _, a, _, _) => {
            a.iter().any(arg)
        }
        Stmt::CasePlace(_, p, _) | Stmt::ReturnPlace(p, _) => place(p),
        Stmt::Enter(_, _, y, _) | Stmt::EnterInstance(_, _, _, y, _) => y == x,
        _ => false,
    }
}

/// Put `before` ahead of the first statement that reads `x`, in the
/// innermost block that holds it. Whether it was placed.
fn place_before(stmts: &mut Vec<Stmt>, x: &str, before: &mut Option<Vec<Stmt>>) -> bool {
    for i in 0..stmts.len() {
        if reads_here(&stmts[i], x) {
            let b = before.take().expect("placed once");
            stmts.splice(i..i, b);
            return true;
        }
        let inner = match &mut stmts[i] {
            Stmt::Block(v) => place_before(v, x, before),
            Stmt::Ite(_, a, b) => in_one(a, x, before) || in_one(b, x, before),
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                arms.iter_mut().any(|a| in_one(&mut a.body, x, before))
            }
            Stmt::Loop(_, b) => in_one(b, x, before),
            _ => false,
        };
        if inner {
            return true;
        }
    }
    false
}

fn in_one(s: &mut Stmt, x: &str, before: &mut Option<Vec<Stmt>>) -> bool {
    if let Stmt::Block(v) = s {
        return place_before(v, x, before);
    }
    if reads_here(s, x) {
        let mut v = before.take().expect("placed once");
        v.push(std::mem::replace(s, Stmt::Skip));
        *s = Stmt::Block(v);
        return true;
    }
    let mut v = vec![std::mem::replace(s, Stmt::Skip)];
    let done = place_before(&mut v, x, before);
    *s = if v.len() == 1 {
        v.pop().unwrap()
    } else {
        Stmt::Block(v)
    };
    done
}

/// The expansion of one use, assigned to `dest`.
fn expand(dest: &Place, def: &FnDecl, args: &[Captured], n: usize) -> Result<Stmt, String> {
    let body = def
        .body
        .as_ref()
        .ok_or("the definition check has no body")?;
    let mut own: HashSet<String> = def.params.iter().map(|p| p.name.clone()).collect();
    declared(body, &mut own);
    let suffix = format!("\u{A78F}u{n}");
    let ren = Ren {
        own: &own,
        suffix: &suffix,
    };
    let mut stmts = match ren.stmt(body) {
        Stmt::Block(v) => v,
        s => vec![s],
    };
    // a block that ends the body is its statements
    while matches!(stmts.last(), Some(Stmt::Block(_))) {
        if let Some(Stmt::Block(inner)) = stmts.pop() {
            stmts.extend(inner);
        }
    }
    // the value of the use: the definition check's last statement returns it
    match stmts.pop() {
        Some(Stmt::Ret(o, g)) if g.is_empty() => {
            stmts.push(Stmt::Assign(dest.clone(), RVal::Use(o)))
        }
        _ => return Err("the template's value is not its last statement".into()),
    }
    fn has_ret(s: &Stmt) -> bool {
        match s {
            Stmt::Ret(..) | Stmt::ReturnPlace(..) => true,
            Stmt::Block(v) => v.iter().any(has_ret),
            Stmt::Ite(_, a, b) => has_ret(a) || has_ret(b),
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                arms.iter().any(|a| has_ret(&a.body))
            }
            Stmt::Loop(_, b) => has_ret(b),
            _ => false,
        }
    }
    if stmts.iter().any(has_ret) {
        return Err("the template returns from the function it is placed in".into());
    }
    // each argument, where the template places it
    for (p, (arg, value)) in def.params.iter().zip(args) {
        let x = ren.n(&p.name);
        let mut before = arg.clone();
        before.push(Stmt::Var(x.clone(), p.ty.clone()));
        before.push(Stmt::Assign(
            Place::Loc(x.clone()),
            RVal::Use(value.clone()),
        ));
        let mut before = Some(before);
        if !place_before(&mut stmts, &x, &mut before) {
            return Err(format!("the template does not place `{}`", p.name));
        }
    }
    Ok(Stmt::Block(stmts))
}

/// Replace each call that stands for a use in `s` by the use's expansion.
pub fn uses(
    s: &mut Stmt,
    captured: &[Use],
    defs: &HashMap<String, FnDecl, impl std::hash::BuildHasher>,
    next: &mut usize,
) -> Result<(), String> {
    match s {
        Stmt::Assign(dest, RVal::Call(name, _, _, _)) if name.contains(USE) => {
            let (def, k) = name.split_once(USE).expect("checked");
            let k: usize = k.parse().map_err(|_| "a malformed use")?;
            let u = captured.get(k).ok_or("a use with no arguments recorded")?;
            let d = match &u.instance {
                Some(d) => d,
                None => defs
                    .get(def)
                    .ok_or_else(|| format!("no core for `{def}`"))?,
            };
            *next += 1;
            let mut e = expand(dest, d, &u.args, *next)?;
            // uses inside the code of a use
            uses(&mut e, captured, defs, next)?;
            *s = e;
        }
        Stmt::Block(v) => {
            for s in v {
                uses(s, captured, defs, next)?;
            }
        }
        Stmt::Ite(_, a, b) => {
            uses(a, captured, defs, next)?;
            uses(b, captured, defs, next)?;
        }
        Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
            for a in arms {
                uses(&mut a.body, captured, defs, next)?;
            }
        }
        Stmt::Loop(_, b) => uses(b, captured, defs, next)?,
        _ => {}
    }
    Ok(())
}
