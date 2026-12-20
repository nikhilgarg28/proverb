//! Complete dynamic-length maps. Process any number of iterations in
//! order, then resume the original loop at the first untouched byte.
use super::bounded::{BYTE, image};
use super::facts::{Facts, element, word};
use Operand::Read;
use Stmt::{Assign, Break, If, Loop, Return};
use Value::{Call, Prim, Use};
use proverb_erase::*;

pub struct DenseMap {
    pub site: StmtId,
    pub input: LocalId,
    pub output: LocalId,
    pub index: LocalId,
    pub count: LocalId,
    pub values: Box<[u8; 256]>,
}

// The narrowing helper must consist of exactly the wrapping conversion.
// A name, signature, or absence of effects at the call site is insufficient.
fn truncate(p: &Program, f: &Function) -> Option<()> {
    let [arg] = f.params.as_slice() else {
        return None;
    };
    let Stmt::Block(block) = &f.statements[f.body?.0] else {
        return None;
    };
    let [a, b] = block.as_slice() else {
        return None;
    };
    let Assign(dst, Value::Convert(Overflow::Wrapping, Read(src), ty)) = &f.statements[a.0] else {
        return None;
    };
    (f.linkage.is_internal()
        && arg.mode == Mode::Value
        && p.types[f.locals[arg.local.0].ty.0] == Type::U32
        && src.as_local()? == arg.local
        && dst.as_local().is_some()
        && p.types[ty.0] == BYTE
        && matches!(&f.statements[b.0],Return(Read(r)) if r == dst))
    .then_some(())
}

pub(super) fn recognize(p: &Program, facts: &Facts<'_>) -> Option<DenseMap> {
    let f = facts.f;
    let top = facts.flat(f.body?)?;
    let [
        Assign(flag, Prim(Op::Gt, _, Read(n), Operand::U32(cap))),
        If(Read(c), fail, ok),
    ] = top.as_slice()
    else {
        return None;
    };
    let count = n.as_local()?;
    if c != flag || *cap < 64 || !matches!(facts.flat(*fail)?.as_slice(), [Return(_)]) {
        return None;
    }
    let main = facts.flat(*ok)?;
    let [
        Assign(i, Use(zero)),
        stmt @ Loop(label, body),
        Return(Read(r)),
    ] = main.as_slice()
    else {
        return None;
    };
    let index = i.as_local()?;
    if word(zero)? != 0 || n != r {
        return None;
    }
    let head = facts.flat(*body)?;
    let [
        Assign(saved, Use(Read(iv))),
        Assign(end, Value::Convert(Overflow::Wrapping, Read(len), _)),
        Assign(test, Prim(Op::Lt, _, Read(lhs), Read(rhs))),
        If(Read(cond), yes, no),
    ] = head.as_slice()
    else {
        return None;
    };
    let exits = |id| matches!(facts.flat(id).as_deref(), Some([Break(l)]) if l == label);
    if iv != i || len != n || lhs != saved || rhs != end || test != cond || !exits(*no) {
        return None;
    }
    let check = facts.flat(*yes)?;
    let [
        Assign(stop, Prim(Op::Ge, _, Read(iv), limit)),
        If(Read(cond), out, step),
    ] = check.as_slice()
    else {
        return None;
    };
    if stop != cond || iv != i || word(limit)? != u64::from(*cap) || !exits(*out) {
        return None;
    }
    let ops = facts.flat(*step)?;
    let [
        Assign(code, Call(classify, args)),
        Assign(byte, Call(narrow, argv)),
        Assign(old, Use(Read(dst))),
        Assign(place, Use(Read(value))),
        Assign(dead, Use(Read(tmp))),
        Assign(next, Prim(Op::Add, Overflow::Proved, Read(iv), one)),
        Assign(to, Use(Read(from))),
        Stmt::Continue(back),
    ] = ops.as_slice()
    else {
        return None;
    };
    let [Arg::Value(Read(src))] = args.as_slice() else {
        return None;
    };
    let [Arg::Value(Read(key))] = argv.as_slice() else {
        return None;
    };
    if key != code
        || dst != place
        || byte != value
        || tmp != old
        || i != iv
        || to != i
        || from != next
        || word(one)? != 1
        || back != label
    {
        return None;
    }
    let input = element(src, index)?;
    let output = element(dst, index)?;
    let param = |id, mode| f.params.iter().any(|a| a.local == id && a.mode == mode);
    if !param(input, Mode::Shared) || !param(output, Mode::Mutable) || !param(count, Mode::Value) {
        return None;
    }
    for id in [input, output] {
        let Type::Array(item, len) = p.types[f.locals[id.0].ty.0] else {
            return None;
        };
        if len != u64::from(*cap) || p.types[item.0] != BYTE {
            return None;
        }
    }
    // No other state crosses an iteration. Only i must be restored at
    // the scalar handoff. All other definitions are fresh and local.
    let mut used: Vec<_> = f.params.iter().map(|p| p.local).collect();
    for dst in [flag, i, saved, end, test, stop, code, byte, old, dead, next] {
        let id = dst.as_local()?;
        if used.contains(&id) {
            return None;
        }
        used.push(id);
    }
    truncate(p, &p.functions[*narrow])?;
    let site = StmtId(f.statements.iter().position(|s| std::ptr::eq(s, *stmt))?);
    Some(DenseMap {
        site,
        input,
        output,
        index,
        count,
        values: image(p, &p.functions[*classify])?,
    })
}
