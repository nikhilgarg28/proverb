//! Materialize the original compiler structures, including names.
//! This is the comparison path. The mapped traversal does not call it.
use crate::format::{self as fmt, Image, Inst, TYPES, Table, take, var, word};
use proverb_erase::*;
use proverb_target::Target;

fn place(i: u8) -> Place {
    Place {
        root: Root::Local(LocalId(i as usize)),
        path: vec![],
    }
}

fn operand(a: fmt::Arg) -> Operand {
    match a {
        fmt::Arg::Local(i) => Operand::Read(place(i)),
        fmt::Arg::Num(n) => Operand::U32(n),
        fmt::Arg::Bool(b) => Operand::Bool(b),
    }
}

fn stmt(s: Inst) -> Option<Stmt> {
    let id = |i: u8| StmtId(i as usize);
    Some(match s {
        Inst::Block(ids) => Stmt::Block(ids.iter().copied().map(id).collect()),
        Inst::If(x, t, f) => Stmt::If(operand(x), id(t), id(f)),
        Inst::Loop(n, b) => Stmt::Loop(n as usize, id(b)),
        Inst::Break(n) => Stmt::Break(n as usize),
        Inst::Continue(n) => Stmt::Continue(n as usize),
        Inst::End(i) => Stmt::End(LocalId(i as usize)),
        Inst::Assert(x) => Stmt::Assert(operand(x)),
        Inst::Return(x) => Stmt::Return(operand(x)),
        Inst::Use(i, x) => Stmt::Assign(place(i), Value::Use(operand(x))),
        Inst::Call(i, f, args) => {
            let mut xs = Vec::new();
            args.each(|x| xs.push(Arg::Value(operand(x))))?;
            Stmt::Assign(place(i), Value::Call(f as usize, xs))
        }
        Inst::Prim(i, op, mode, x, y) => {
            Stmt::Assign(place(i), Value::Prim(op, mode, operand(x), operand(y)))
        }
    })
}

fn string<'a>(s: &mut &'a [u8]) -> Option<&'a str> {
    let len = var(s)? as usize;
    std::str::from_utf8(take(s, len)?).ok()
}

pub fn decode(bytes: &[u8], mut names: &[u8]) -> Option<Program> {
    let img = Image::open(bytes)?;
    let n = word(&mut names)?;
    let mut pool = vec![];
    for _ in 0..n {
        pool.push(string(&mut names)?);
    }
    let table = Table::read(names, img.n, 4)?;
    let mut p = Program {
        target: Some(Target::LITTLE_64),
        functions: Vec::with_capacity(img.n),
        ..Default::default()
    };
    for &t in img.types {
        p.types.push(TYPES.get(t as usize)?.clone());
    }
    for i in 0..img.n {
        let mut record = table.get(i)?;
        let f = img.function(i)?;
        let name = string(&mut record)?.to_owned();
        let mut locals = Vec::with_capacity(f.locals.len());
        for &t in f.locals {
            let name = pool.get(var(&mut record)? as usize)?.to_string();
            locals.push(Local {
                name,
                ty: TypeId(t as usize),
            });
        }
        if !record.is_empty() {
            return None;
        }
        let mut statements = Vec::with_capacity(f.count as usize);
        for j in 0..f.count {
            statements.push(stmt(f.instruction(j)?)?);
        }
        p.functions.push(Function {
            name,
            linkage: Linkage::Internal,
            params: (0..f.params)
                .map(|j| Param {
                    local: LocalId(j as usize),
                    mode: Mode::Value,
                })
                .collect(),
            locals,
            result: TypeId(f.result as usize),
            body: Some(StmtId(f.entry as usize)),
            statements,
        });
    }
    Some(p)
}
