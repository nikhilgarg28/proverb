//! Strip-mine a closed, effect-free recurrence over wrapping u32s.
//! Replacing iterations requires matching every operation, including the
//! old-value reads generated for element replacement.
use proverb_erase::*;

pub(super) const WIDTH: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Step {
    pub mul: u32,
    pub add: u32,
}
impl Step {
    // Composition in Z/(2^32). No inverse or odd multiplier required.
    pub fn then(self, next: Step) -> Step {
        Step {
            mul: self.mul.wrapping_mul(next.mul),
            add: self.add.wrapping_mul(next.mul).wrapping_add(next.add),
        }
    }
}

pub(super) struct Fill {
    pub index: LocalId,
    pub state: LocalId,
    pub prefix: u64,
    pub step: Step,
    pub outputs: Vec<(LocalId, u32)>,
}

impl Fill {
    // For output j, lane i starts at T^(m*i+j+1)(seed), where m is the
    // number of outputs. Each new block advances all lanes by T^(m*WIDTH).
    pub fn coefficients(&self) -> (Vec<Vec<Step>>, Step) {
        let mut lanes = vec![Vec::with_capacity(WIDTH); self.outputs.len()];
        let mut current = Step { mul: 1, add: 0 };
        for _ in 0..WIDTH {
            for output in &mut lanes {
                current = current.then(self.step);
                output.push(current);
            }
        }
        (lanes, current)
    }
}

pub(super) fn constant(p: &Program, v: &Value, op: Op, source: &Place) -> Option<u32> {
    match v {
        Value::Prim(actual, Overflow::Wrapping, Operand::Read(src), Operand::U32(k))
            if *actual == op && src == source =>
        {
            Some(*k)
        }
        Value::Call(callee, args)
            if proverb_codegen::wrapping_op(&p.functions[*callee]) == Some(op) =>
        {
            let [Arg::Value(Operand::Read(src)), Arg::Value(Operand::U32(k))] = args.as_slice()
            else {
                return None;
            };
            (src == source).then_some(*k)
        }
        _ => None,
    }
}

pub(super) fn recognize(p: &Program, f: &Function, id: usize, body: StmtId) -> Option<Fill> {
    use Operand::Read;
    use Stmt::{Assign, Block};
    use Value::{Prim, Use};
    let get = |s: &StmtId| &f.statements[s.0];
    let Block(head) = get(&body) else { return None };
    let [test, branch] = head.as_slice() else {
        return None;
    };
    let Assign(
        flag,
        Prim(
            Op::Lt,
            _,
            Read(counter),
            Operand::Integer {
                bits: 64,
                signed: false,
                value: IntegerValue::Unsigned(limit),
            },
        ),
    ) = get(test)
    else {
        return None;
    };
    let Stmt::If(Read(cond), yes, no) = get(branch) else {
        return None;
    };
    let (Block(work), Block(exit)) = (get(yes), get(no)) else {
        return None;
    };
    let index = counter.as_local()?;
    let limit = u64::try_from(*limit).ok()?;
    if flag != cond
        || limit < 1024
        || work.len() > 48
        || exit.len() > 2
        || !matches!(
            p.types[f.locals[index.0].ty.0],
            Type::Integer {
                bits: 64,
                signed: false
            }
        )
    {
        return None;
    }
    // End has no runtime effect. Do not skip an exit action or a check.
    let live = |s: &&Stmt| !matches!(s, Stmt::End(_));
    let mut out = exit.iter().map(get).filter(live);
    if !matches!(out.next(), Some(Stmt::Break(l)) if *l == id) || out.next().is_some() {
        return None;
    }
    let mut statements = work.iter().map(get).filter(live);
    let (
        Some(Stmt::Continue(l)),
        Some(Assign(dst, Use(Read(new_index)))),
        Some(Assign(
            inc,
            Prim(
                Op::Add,
                Overflow::Proved,
                Read(i),
                Operand::Integer {
                    bits: 64,
                    signed: false,
                    value: IntegerValue::Unsigned(1),
                },
            ),
        )),
    ) = (
        statements.next_back(),
        statements.next_back(),
        statements.next_back(),
    )
    else {
        return None;
    };
    if *l != id || dst != counter || i != counter || inc != new_index {
        return None;
    }

    // All writes must go to distinct private slots, apart from the
    // deliberate updates of state and counter. Exclude borrowed parameters.
    let mut seen = vec![index, flag.as_local()?, inc.as_local()?];
    let mut outputs = Vec::new();
    let mut recurrence = None;
    while let Some(stmt) = statements.next() {
        let (
            Assign(product, mul),
            Assign(sum, add),
            Assign(state, Use(Read(next))),
            Assign(value, Prim(Op::Shr, Overflow::Wrapping, Read(word), Operand::U32(shift))),
            Assign(old, Use(Read(element))),
            Assign(store, Use(Read(source))),
            Assign(discard, Use(Read(previous))),
        ) = (
            stmt,
            statements.next()?,
            statements.next()?,
            statements.next()?,
            statements.next()?,
            statements.next()?,
            statements.next()?,
        )
        else {
            return None;
        };
        let (Root::Local(array), [Proj::Element(Index::Local(at))]) =
            (store.root, store.path.as_slice())
        else {
            return None;
        };
        let Type::Array(item, len) = p.types[f.locals[array.0].ty.0] else {
            return None;
        };
        let seed = state.as_local()?;
        if next != sum
            || word != state
            || *shift >= 32
            || source != value
            || store != element
            || old != previous
            || *at != index
            || len < limit
            || p.types[item.0] != Type::U32
            || p.types[f.locals[seed.0].ty.0] != Type::U32
            || outputs.len() == 2
        {
            return None;
        }
        let step = Step {
            mul: constant(p, mul, Op::Mul, state)?,
            add: constant(p, add, Op::Add, product)?,
        };
        if recurrence.is_some_and(|pair| pair != (seed, step)) {
            return None;
        }
        recurrence = Some((seed, step));
        outputs.push((array, *shift));
        seen.extend([
            product.as_local()?,
            sum.as_local()?,
            value.as_local()?,
            old.as_local()?,
            discard.as_local()?,
            array,
        ]);
    }
    let (state, step) = recurrence?;
    seen.push(state);
    if seen.iter().enumerate().any(|(i, l)| seen[..i].contains(l))
        || f.params
            .iter()
            .any(|a| a.mode != Mode::Value && seen.contains(&a.local))
    {
        return None;
    }
    // Leave at least one complete scalar iteration so every temporary,
    // including the replaced element, has its exact final value.
    let prefix = (limit - 1) / WIDTH as u64 * WIDTH as u64;
    Some(Fill {
        index,
        state,
        step,
        prefix,
        outputs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_lane_and_block_matches_scalar_iteration() {
        for (mul, add) in [
            (0, 17),
            (1, 0),
            (2, 9),
            (u32::MAX, u32::MAX),
            (214013, 2531011),
        ] {
            for count in [1, 2] {
                let fill = Fill {
                    index: LocalId(0),
                    state: LocalId(1),
                    prefix: 1024,
                    step: Step { mul, add },
                    outputs: (0..count).map(|i| (LocalId(2 + i), 13)).collect(),
                };
                let (lanes, jump) = fill.coefficients();
                for seed in [0u32, 1, 0x80000000, u32::MAX] {
                    let mut scalar = seed;
                    let mut states: Vec<Vec<_>> = lanes
                        .iter()
                        .map(|output| {
                            output
                                .iter()
                                .map(|c| seed.wrapping_mul(c.mul).wrapping_add(c.add))
                                .collect()
                        })
                        .collect();
                    for _ in 0..17 {
                        for i in 0..WIDTH {
                            for output in &mut states {
                                scalar = scalar.wrapping_mul(mul).wrapping_add(add);
                                assert_eq!(output[i], scalar);
                                output[i] = output[i].wrapping_mul(jump.mul).wrapping_add(jump.add);
                            }
                        }
                    }
                }
            }
        }
    }
}
