//! Strip-mine a closed, effect-free recurrence over wrapping u32s.
//! Replacing iterations requires matching every operation, including the
//! old-value reads generated for element replacement.
use proverb_erase::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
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

pub struct Fill {
    pub index: LocalId,
    pub state: LocalId,
    pub limit: u64,
    pub step: Step,
    pub outputs: Vec<(LocalId, u32)>,
}

impl Fill {
    // For output j, lane i starts at T^(m*i+j+1)(seed), where m is the
    // number of outputs. Each new block advances all lanes by T^(m*WIDTH).
    pub fn coefficients(&self, width: usize) -> (Vec<Vec<Step>>, Step) {
        let mut lanes = vec![Vec::with_capacity(width); self.outputs.len()];
        let mut current = Step { mul: 1, add: 0 };
        for _ in 0..width {
            for output in &mut lanes {
                current = current.then(self.step);
                output.push(current);
            }
        }
        (lanes, current)
    }
}

pub(super) fn recognize(
    p: &Program,
    f: &Function,
    info: &super::facts::Counted<'_>,
) -> Option<Fill> {
    use super::facts::wrapping_constant;
    use Operand::Read;
    use Stmt::Assign;
    use Value::{Prim, Use};
    let index = info.index;
    if !matches!(
        p.types[f.locals[index.0].ty.0],
        Type::Integer {
            bits: 64,
            signed: false
        }
    ) {
        return None;
    }
    let limit = info.limit;
    let mut statements = info.ops.iter().copied();
    // All writes must go to distinct private slots, apart from the
    // deliberate updates of state and counter. Exclude borrowed parameters.
    let mut seen = vec![index, info.flag, info.increment];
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
            mul: wrapping_constant(p, mul, Op::Mul, state)?,
            add: wrapping_constant(p, add, Op::Add, product)?,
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
    Some(Fill {
        index,
        state,
        step,
        limit,
        outputs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const WIDTH: usize = 64;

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
                    limit: 1024,
                    step: Step { mul, add },
                    outputs: (0..count).map(|i| (LocalId(2 + i), 13)).collect(),
                };
                let (lanes, jump) = fill.coefficients(WIDTH);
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
