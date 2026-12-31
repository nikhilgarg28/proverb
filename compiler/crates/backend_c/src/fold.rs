//! A temporary can disappear only if its whole lifetime is the adjacent
//! producer and consumer. C may choose the order of subexpressions, so a
//! consumer with another potentially observable evaluation keeps its temp.
use super::*;

pub(super) struct Folds {
    pub next: Vec<bool>,
    pub omitted: Vec<bool>,
}

impl Folds {
    pub fn new(p: &Program, f: &Function) -> Self {
        let mut uses = vec![0; f.locals.len()];
        for param in &f.params {
            uses[param.local.0] += 1;
        }
        for stmt in &f.statements {
            locals(stmt, |id| uses[id.0] += 1);
        }
        let mut next = vec![false; f.statements.len()];
        let mut omitted = vec![false; f.locals.len()];
        for stmt in &f.statements {
            let Stmt::Block(children) = stmt else {
                continue;
            };
            for pair in children.windows(2) {
                let Stmt::Assign(dest, value) = &f.statements[pair[0].0] else {
                    continue;
                };
                let Some(id) = dest.as_local() else { continue };
                if uses[id.0] != 2
                    || !f.locals[id.0].name.starts_with("$t")
                    || p.zero_sized(f.locals[id.0].ty)
                    || matches!(
                        value,
                        Value::ArrayRepeat(_) | Value::Call(..) | Value::CallPtr(..)
                    )
                {
                    continue;
                }
                let match_operand = |operand: &Operand| matches!(operand, Operand::Read(place) if place.as_local() == Some(id));
                let may_inline = match &f.statements[pair[1].0] {
                    Stmt::Return(o) | Stmt::If(o, ..) => match_operand(o),
                    Stmt::Assign(target, Value::Use(o)) => {
                        target.as_local().is_some() && match_operand(o)
                    }
                    Stmt::Assign(target, Value::Prim(_, _, a, b)) => {
                        let constant = |o: &Operand| {
                            matches!(
                                o,
                                Operand::Integer { .. }
                                    | Operand::U32(_)
                                    | Operand::Bool(_)
                                    | Operand::Char(_)
                            )
                        };
                        target.as_local().is_some()
                            && ((match_operand(a) && constant(b))
                                || (match_operand(b) && constant(a)))
                    }
                    _ => false,
                };
                if may_inline {
                    next[pair[0].0] = true;
                    omitted[id.0] = true;
                }
            }
        }
        Self { next, omitted }
    }
}

fn locals(s: &Stmt, mut local: impl FnMut(LocalId)) {
    fn index(i: Index, local: &mut impl FnMut(LocalId)) {
        if let Index::Local(id) | Index::Deref(id) = i {
            local(id);
        }
    }
    fn place(p: &Place, local: &mut impl FnMut(LocalId)) {
        if let Root::Local(id) = p.root {
            local(id);
        }
        for proj in &p.path {
            if let Proj::Element(i) = *proj {
                index(i, local);
            }
        }
    }
    s.for_each_operand(|o| {
        if let Operand::Read(p) = o {
            place(p, &mut local);
        }
    });
    match s {
        Stmt::Assign(dest, v) => {
            place(dest, &mut local);
            match v {
                Value::Address(p) | Value::Len(p, _) => place(p, &mut local),
                Value::Load(id) => local(*id),
                Value::Range(p, a, b) => {
                    place(p, &mut local);
                    index(*a, &mut local);
                    index(*b, &mut local);
                }
                Value::Call(_, args) | Value::CallPtr(_, args) => {
                    for arg in args {
                        if let Arg::Moved(p) | Arg::Shared(p) | Arg::Mutable(p) = arg {
                            place(p, &mut local);
                        }
                    }
                }
                _ => (),
            }
        }
        Stmt::Store(id, _) => local(*id),
        Stmt::Atomic { at, old, .. } => {
            place(at, &mut local);
            if let Some(old) = old {
                place(old, &mut local);
            }
        }
        Stmt::CompareExchange { at, old, done, .. } => {
            for p in [at, old, done] {
                place(p, &mut local);
            }
        }
        Stmt::Case(..) | Stmt::CasePlace(..) | Stmt::CaseMove(..) | Stmt::CaseShared(..) => {
            let arms = match s {
                Stmt::Case(_, arms) => arms,
                Stmt::CasePlace(p, arms) | Stmt::CaseMove(p, arms) | Stmt::CaseShared(p, arms) => {
                    place(p, &mut local);
                    arms
                }
                _ => unreachable!(),
            };
            for arm in arms {
                for id in &arm.binds {
                    local(*id);
                }
            }
        }
        _ => (),
    }
}
