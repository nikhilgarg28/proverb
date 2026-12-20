//! Tabulate a small, guarded scalar domain by evaluating the actual erased
//! operations. No speculation about a recurrence outside the enumerated range.
//! The entire candidate fails on unsupported effects, traps or budget exhaustion.
use super::facts::Facts;
use proverb_erase::*;
use std::collections::HashMap;

pub struct Table {
    /// Entry i is the result for input i. All larger inputs return fallback.
    pub values: Vec<u32>,
    pub fallback: u32,
}

pub(super) fn candidate(f: &Function) -> bool {
    f.params.len() == 1
        && f.locals.len() <= 32
        && f.statements.len() <= 24
        && f.statements.iter().any(|s| {
            matches!(
                s,
                Stmt::Assign(_, Value::Prim(Op::Gt, _, _, Operand::U32(1..=255)))
            )
        })
}

pub(super) fn table(
    p: &Program,
    facts: &Facts<'_>,
    dependencies: &mut Vec<usize>,
) -> Option<Table> {
    let f = facts.f;
    let [arg] = f.params.as_slice() else {
        return None;
    };
    let top = facts.flat(f.body?)?;
    let [
        Stmt::Assign(flag, Value::Prim(Op::Gt, _, Operand::Read(input), Operand::U32(limit))),
        Stmt::If(Operand::Read(condition), high, low),
    ] = top.as_slice()
    else {
        return None;
    };
    if input.as_local()? != arg.local
        || flag.as_local().is_none()
        || flag != condition
        || arg.mode != Mode::Value
        || p.types[f.locals[arg.local.0].ty.0] != Type::U32
        || p.types[f.result.0] != Type::U32
        || *limit > 255
    {
        return None;
    }
    let default = facts.flat(*high)?;
    let [Stmt::Return(Operand::U32(fallback))] = default.as_slice() else {
        return None;
    };
    // Restrict the cost to wrappers of a directly recursive helper.
    let calls = facts.flat(*low)?;
    let callee = calls.iter().find_map(|s| match s {
        Stmt::Assign(_, Value::Call(id, _)) => Some(*id),
        _ => None,
    })?;
    dependencies.push(callee);
    let helper = &p.functions[callee];
    if helper.statements.len() > 96
        || !helper
            .statements
            .iter()
            .any(|s| matches!(s, Stmt::Assign(_,Value::Call(id,_)) if *id == callee))
    {
        return None;
    }
    let mut eval = Eval {
        p,
        dependencies,
        fuel: 48_000,
        memo: HashMap::new(),
    };
    let values = (0..=*limit)
        .map(|n| {
            let mut locals = vec![None; f.locals.len()];
            locals[arg.local.0] = Some(Data::Word(n));
            locals[flag.as_local()?.0] = Some(Data::Bool(false));
            eval.run(f, *low, locals, 0)?.word()
        })
        .collect::<Option<_>>()?;
    Some(Table {
        values,
        fallback: *fallback,
    })
}

#[derive(Clone, Copy)]
enum Data {
    Word(u32),
    Bool(bool),
    Pair(u32, bool),
}
impl Data {
    fn word(self) -> Option<u32> {
        if let Self::Word(n) = self {
            Some(n)
        } else {
            None
        }
    }
}
type Slot = Option<Data>;

fn read(locals: &[Slot], value: &Operand) -> Slot {
    match value {
        Operand::U32(n) => Some(Data::Word(*n)),
        Operand::Bool(b) => Some(Data::Bool(*b)),
        Operand::Read(src) => {
            let Root::Local(id) = src.root else {
                return None;
            };
            match (locals[id.0]?, src.path.as_slice()) {
                (x, []) => Some(x),
                (Data::Pair(n, _), [Proj::Field(0)]) => Some(Data::Word(n)),
                (Data::Pair(_, b), [Proj::Field(1)]) => Some(Data::Bool(b)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn primitive(op: Op, mode: Overflow, a: u32, b: u32) -> Slot {
    let (n, overflow) = match op {
        Op::Eq => return Some(Data::Bool(a == b)),
        Op::Ne => return Some(Data::Bool(a != b)),
        Op::Lt => return Some(Data::Bool(a < b)),
        Op::Gt => return Some(Data::Bool(a > b)),
        Op::Le => return Some(Data::Bool(a <= b)),
        Op::Ge => return Some(Data::Bool(a >= b)),
        Op::Add => a.overflowing_add(b),
        Op::Sub => a.overflowing_sub(b),
        Op::Mul => a.overflowing_mul(b),
        _ => return None,
    };
    match mode {
        Overflow::Flag => Some(Data::Bool(overflow)),
        Overflow::Wrapping => Some(Data::Word(n)),
        Overflow::Proved | Overflow::Checked => (!overflow).then_some(Data::Word(n)),
    }
}

struct Eval<'a> {
    p: &'a Program,
    dependencies: &'a mut Vec<usize>,
    fuel: usize,
    memo: HashMap<(usize, [u32; 2]), Data>,
}
impl Eval<'_> {
    fn call(&mut self, id: usize, args: &[Arg], caller: &[Slot], depth: usize) -> Slot {
        if depth >= 64 || args.len() > 2 {
            return None;
        }
        if !self.dependencies.contains(&id) {
            if self.dependencies.len() >= 8 {
                return None;
            }
            self.dependencies.push(id);
        }
        let f = &self.p.functions[id];
        if !f.linkage.is_internal() || f.statements.len() > 96 || f.locals.len() > 32 {
            return None;
        }
        let mut key = [0; 2];
        for (i, arg) in args.iter().enumerate() {
            let Arg::Value(x) = arg else { return None };
            key[i] = read(caller, x)?.word()?;
        }
        if let Some(value) = self.memo.get(&(id, key)) {
            return Some(*value);
        }
        let mut locals = vec![None; f.locals.len()];
        for (i, param) in f.params.iter().enumerate() {
            if param.mode != Mode::Value {
                return None;
            }
            locals[param.local.0] = Some(Data::Word(key[i]));
        }
        let result = self.run(f, f.body?, locals, depth + 1)?;
        if self.memo.len() >= 4096 {
            return None;
        }
        self.memo.insert((id, key), result);
        Some(result)
    }

    fn run(&mut self, f: &Function, root: StmtId, mut locals: Vec<Slot>, depth: usize) -> Slot {
        // A loop marker is an exit target for an erased conditional.
        // Reaching it normally would repeat the body, so decline instead.
        let mut work = vec![Ok(root)];
        while let Some(next) = work.pop() {
            self.fuel = self.fuel.checked_sub(1)?;
            let s = &f.statements[next.ok()?.0];
            match s {
                Stmt::Block(children) if children.len() <= 96 => {
                    work.extend(children.iter().rev().copied().map(Ok));
                }
                Stmt::Loop(label, body) => {
                    work.push(Err(*label));
                    work.push(Ok(*body));
                }
                Stmt::Break(label) => {
                    let target = work.iter().rposition(|item| *item == Err(*label))?;
                    work.truncate(target);
                }
                Stmt::If(cond, yes, no) => {
                    let Data::Bool(b) = read(&locals, cond)? else {
                        return None;
                    };
                    work.push(Ok(if b { *yes } else { *no }));
                }
                Stmt::End(_) => (),
                Stmt::Return(x) => return read(&locals, x),
                Stmt::Assign(dst, value) => {
                    let slot = dst.as_local()?;
                    let data = match value {
                        Value::Use(x) => read(&locals, x)?,
                        Value::Call(id, args) => self.call(*id, args, &locals, depth)?,
                        Value::Prim(op, mode, x, y) => primitive(
                            *op,
                            *mode,
                            read(&locals, x)?.word()?,
                            read(&locals, y)?.word()?,
                        )?,
                        Value::Struct(_, args) => {
                            let [x, y] = args.as_slice() else { return None };
                            let Data::Bool(b) = read(&locals, y)? else {
                                return None;
                            };
                            Data::Pair(read(&locals, x)?.word()?, b)
                        }
                        _ => return None,
                    };
                    locals[slot.0] = Some(data);
                }
                _ => return None,
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evaluation_preserves_overflow_behavior() {
        for (op, x, y, wrapped) in [
            (Op::Add, u32::MAX, 1, 0),
            (Op::Sub, 0, 1, u32::MAX),
            (Op::Mul, u32::MAX, 2, u32::MAX - 1),
        ] {
            assert!(primitive(op, Overflow::Checked, x, y).is_none());
            assert!(primitive(op, Overflow::Proved, x, y).is_none());
            assert!(matches!(
                primitive(op, Overflow::Flag, x, y),
                Some(Data::Bool(true))
            ));
            assert_eq!(
                primitive(op, Overflow::Wrapping, x, y).unwrap().word(),
                Some(wrapped)
            );
        }
        assert!(primitive(Op::Div, Overflow::Checked, 1, 0).is_none());
    }
}
