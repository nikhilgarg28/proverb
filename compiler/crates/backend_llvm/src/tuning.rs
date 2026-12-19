//! Release cost heuristics. Neither decision licenses dropping operations or
//! attaching semantic flags. LLVM still decides which calls it can reuse.
use proverb_codegen::native_layout::Layout;
use proverb_erase::*;

/// For f(x-a) and f(x-b), expanding both one level may expose two
/// evaluations of f(x-a-b). Leave all checks, effects and call order intact.
pub(super) fn expand_siblings(p: &Program, layouts: &[Layout], id: usize) -> bool {
    let f = &p.functions[id];
    let [
        Param {
            local,
            mode: Mode::Value,
        },
    ] = f.params.as_slice()
    else {
        return false;
    };
    if !f.linkage.is_internal()
        || f.statements.len() > 64
        || f.locals.len() > 24
        || !matches!(
            p.types[f.locals[local.0].ty.0],
            Type::U32 | Type::Integer { .. }
        )
        || f.locals.iter().any(|l| layouts[l.ty.0].size > 16)
    {
        return false;
    }
    let mut calls = 0;
    for s in &f.statements {
        match s {
            Stmt::Assign(_, Value::Call(callee, _)) if *callee == id => calls += 1,
            Stmt::Continue(_) => return false,
            _ => {}
        }
    }
    if calls != 2 {
        return false;
    }
    f.statements.iter().any(|s| {
        let Stmt::Block(block) = s else { return false };
        let mut steps = block.windows(2).filter_map(|pair| {
            let Stmt::Assign(tmp, Value::Prim(Op::Sub, Overflow::Proved, Operand::Read(x), step)) =
                &f.statements[pair[0].0]
            else {
                return None;
            };
            let Stmt::Assign(_, Value::Call(callee, args)) = &f.statements[pair[1].0] else {
                return None;
            };
            if *callee != id
                || x.as_local() != Some(*local)
                || !matches!(args.as_slice(), [Arg::Value(Operand::Read(a))] if a == tmp)
            {
                return None;
            }
            match step {
                Operand::U32(n) if *n > 0 => Some(u128::from(*n)),
                Operand::Integer {
                    value: IntegerValue::Unsigned(n),
                    ..
                } if *n > 0 => Some(*n),
                _ => None,
            }
        });
        matches!((steps.next(), steps.next()), (Some(a), Some(b)) if a != b)
    })
}

/// On a simple loop marking words with a runtime stride, computing a
/// vector trip count may add divisions and scatter stores. Look only at
/// the straight-line block ending in the backedge. Keep reductions and
/// contiguous fills available to the vectorizer.
pub(super) fn strided_fill(
    p: &Program,
    f: &Function,
    block: &[StmtId],
    active: impl Fn(usize) -> bool,
) -> bool {
    let Some((last, block)) = block.split_last() else {
        return false;
    };
    let Stmt::Continue(inner) = f.statements[last.0] else {
        return false;
    };
    let mut index = None;
    let mut stored = false;
    let mut next = None;
    let mut advanced = false;
    for s in block {
        let Stmt::Assign(dst, value) = &f.statements[s.0] else {
            if matches!(f.statements[s.0], Stmt::End(_)) {
                continue;
            }
            return false;
        };
        match value {
            Value::Convert(_, Operand::Read(x), _) if index.is_none() => {
                index = x.as_local().zip(dst.as_local());
            }
            Value::Use(Operand::U32(_)) if !stored => {
                let [Proj::Element(Index::Local(subscript))] = dst.path.as_slice() else {
                    return false;
                };
                if !matches!(index, Some((_, i)) if i == *subscript) {
                    return false;
                }
                stored = true;
            }
            Value::Use(Operand::Read(source)) if dst.as_local().is_some() => {
                if matches!(index, Some((counter, _)) if dst.as_local() == Some(counter)) {
                    if next.is_none() || source.as_local() != next {
                        return false;
                    }
                    advanced = true;
                }
            }
            _ if stored && next.is_none() => {
                let (counter, stride) = match value {
                    Value::Prim(Op::Add, _, Operand::Read(a), Operand::Read(b)) => (a, b),
                    Value::Call(callee, args)
                        if proverb_codegen::wrapping_op(&p.functions[*callee]) == Some(Op::Add) =>
                    {
                        let [Arg::Value(Operand::Read(a)), Arg::Value(Operand::Read(b))] =
                            args.as_slice()
                        else {
                            return false;
                        };
                        (a, b)
                    }
                    _ => return false,
                };
                if !matches!(index, Some((i, _)) if counter.as_local() == Some(i))
                    || stride.as_local().is_none()
                {
                    return false;
                }
                next = dst.as_local();
            }
            _ => return false,
        }
    }
    // Only repeated setup costs warrant this tradeoff. A structured
    // conditional also uses Loop/Break, so require a real outer backedge.
    advanced
        && f.statements
            .iter()
            .any(|s| matches!(s, Stmt::Continue(outer) if *outer != inner && active(*outer)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_codegen::native_layout::layouts;

    #[test]
    fn only_expand_two_different_proved_offsets_in_one_block() {
        let local = |i| Place::local(LocalId(i));
        let read = |i| Operand::Read(local(i));
        let sub = |i, mode, n| {
            Stmt::Assign(
                local(i),
                Value::Prim(Op::Sub, mode, read(0), Operand::U32(n)),
            )
        };
        let call = |i| Stmt::Assign(local(i + 1), Value::Call(0, vec![Arg::Value(read(i))]));
        let fun = Function {
            name: "ways".into(),
            linkage: Linkage::Internal,
            params: vec![Param {
                local: LocalId(0),
                mode: Mode::Value,
            }],
            result: TypeId(0),
            locals: vec![
                Local {
                    name: String::new(),
                    ty: TypeId(0)
                };
                5
            ],
            body: Some(StmtId(5)),
            statements: vec![
                sub(1, Overflow::Proved, 1),
                call(1),
                sub(3, Overflow::Proved, 3),
                call(3),
                Stmt::Return(read(4)),
                Stmt::Block((0..5).map(StmtId).collect()),
            ],
        };
        let mut p = Program {
            types: vec![Type::U32],
            functions: vec![fun],
            ..Program::default()
        };
        let layout = layouts(&p).unwrap();
        assert!(expand_siblings(&p, &layout, 0));
        for (mode, n) in [
            (Overflow::Proved, 1),
            (Overflow::Wrapping, 3),
            (Overflow::Checked, 3),
        ] {
            p.functions[0].statements[2] = sub(3, mode, n);
            assert!(!expand_siblings(&p, &layout, 0));
        }
        p.functions[0].statements[2] = sub(3, Overflow::Proved, 3);
        p.functions[0].statements[5] = Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(6)]);
        p.functions[0]
            .statements
            .push(Stmt::Block(vec![StmtId(2), StmtId(3), StmtId(4)]));
        assert!(!expand_siblings(&p, &layout, 0));
    }

    #[test]
    fn scalar_hint_needs_an_outer_backedge_and_a_variable_step() {
        let local = |i| Place::local(LocalId(i));
        let read = |i| Operand::Read(local(i));
        let add = |stride| {
            Stmt::Assign(
                local(4),
                Value::Prim(Op::Add, Overflow::Proved, read(0), stride),
            )
        };
        let mut f = Function {
            name: "mark".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![],
            body: None,
            statements: vec![
                Stmt::Assign(
                    local(1),
                    Value::Convert(Overflow::Proved, read(0), TypeId(1)),
                ),
                Stmt::Assign(
                    local(2).element(Index::Local(LocalId(1))),
                    Value::Use(Operand::U32(1)),
                ),
                add(read(3)),
                Stmt::Assign(local(0), Value::Use(read(4))),
                Stmt::Continue(2),
                Stmt::Continue(1),
            ],
        };
        let p = Program::default();
        let block = (0..5).map(StmtId).collect::<Vec<_>>();
        assert!(strided_fill(&p, &f, &block, |_| true));
        assert!(!strided_fill(&p, &f, &block, |l| l == 2));
        f.statements[2] = add(Operand::U32(1));
        assert!(!strided_fill(&p, &f, &block, |_| true));
        f.statements[2] = add(read(3));
        f.statements[1] = Stmt::Assign(
            local(2).element(Index::Local(LocalId(1))),
            Value::Use(read(4)),
        );
        assert!(!strided_fill(&p, &f, &block, |_| true));
    }
}
