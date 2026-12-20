//! A complete stream followed by a pure, threshold-based reduction.
//! All cuts are expressed on the original unsigned word, before projection.
use super::*;

#[derive(Clone, Copy)]
pub enum Stream {
    Words(LocalId),
    Affine { producer: StmtId, seed: LocalId },
}

pub enum ThresholdOp {
    /// Ordered (exclusive upper bound, weight) pairs followed by a default.
    Weights(Vec<(u32, u32)>, u32),
    /// Count changes of the predicate word < cut on adjacent words.
    Changes(u32),
}

pub struct Threshold {
    pub stream: Stream,
    pub count: u64,
    pub op: ThresholdOp,
}

fn cut_before_shift(cut: u32, shift: u32) -> Option<u32> {
    // (x >> k) < t iff x < t * 2^k. Reject an unrepresentable cut.
    if shift >= 32 || cut == 0 {
        return None;
    }
    (u64::from(cut) << shift).try_into().ok()
}

impl<'a> Match<'a> {
    pub(super) fn threshold(mut self, top: &[&Stmt]) -> Option<Threshold> {
        let [
            init @ ..,
            Assign(sum, Use(U32(0))),
            Assign(index, Use(zero)),
            consumer,
            Stmt::Return(Read(ret)),
        ] = top
        else {
            return None;
        };
        if word(zero)? != 0 || ret != sum {
            return None;
        }
        self.fresh(sum)?;
        let i = self.fresh(index)?;
        let (limit, ops) = self.counted(consumer, i)?;
        let (array, cut, adjacent) = match ops {
            [
                Assign(sample, Use(Read(at))),
                test,
                branch,
                Assign(tmp, add),
                Assign(dst, Use(Read(v))),
            ] => {
                let (Read(acc), Read(weight)) = wrapping(self.p, add, Op::Add)? else {
                    return None;
                };
                if acc != sum || dst != sum || tmp != v {
                    return None;
                }
                self.fresh(sample)?;
                self.fresh(weight)?;
                self.fresh(tmp)?;
                let mut cuts = Vec::new();
                let last = self.weights(test, branch, sample, weight, &mut cuts)?;
                (element(at, i)?, ThresholdOp::Weights(cuts, last), false)
            }
            [
                Assign(left, Prim(Op::Lt, Overflow::Checked, Read(a), U32(x))),
                Assign(inc, Prim(Op::Add, Overflow::Proved, Read(src), one)),
                Assign(right, Prim(Op::Lt, Overflow::Checked, Read(b), U32(y))),
                Assign(flag, Prim(Op::Ne, Overflow::Checked, Read(l), Read(r))),
                branch,
            ] => {
                let array = element(a, i)?;
                let j = self.fresh(inc)?;
                if x != y
                    || src != index
                    || word(one)? != 1
                    || element(b, j)? != array
                    || left != l
                    || right != r
                {
                    return None;
                }
                self.fresh(left)?;
                self.fresh(right)?;
                self.fresh(flag)?;
                let (yes, no) = self.arms(flag, branch)?;
                let [Assign(tmp, add), Assign(dst, Use(Read(v)))] = yes.as_slice() else {
                    return None;
                };
                let (Read(acc), U32(1)) = wrapping(self.p, add, Op::Add)? else {
                    return None;
                };
                if !no.is_empty() || acc != sum || dst != sum || tmp != v {
                    return None;
                }
                self.fresh(tmp)?;
                (array, ThresholdOp::Changes(*x), true)
            }
            _ => return None,
        };
        let count = limit.checked_add(u64::from(adjacent))?;
        if self.array(array, count)? != &Type::U32 {
            return None;
        }
        let (stream, shift) = match init {
            [] => {
                self.parameter(array, Mode::Shared)?;
                (Stream::Words(array), 0)
            }
            [
                Assign(a, Value::ArrayRepeat(U32(_))),
                Assign(state, Use(Read(seed))),
                Assign(start, Use(z)),
                producer,
            ] => {
                let seed = seed.as_local()?;
                self.parameter(seed, Mode::Value)?;
                let producer = self.facts.counted(producer)?.id;
                let fill = self.plan.fill(producer)?;
                let [(out, shift)] = fill.outputs.as_slice() else {
                    return None;
                };
                if self.fresh(a)? != array
                    || *out != array
                    || self.fresh(state)? != fill.state
                    || start != index
                    || word(z)? != 0
                    || fill.index != i
                    || fill.limit != count
                {
                    return None;
                }
                (Stream::Affine { producer, seed }, *shift)
            }
            _ => return None,
        };
        let mut op = cut;
        match &mut op {
            ThresholdOp::Changes(c) => *c = cut_before_shift(*c, shift)?,
            ThresholdOp::Weights(cuts, _) => {
                for (c, _) in cuts {
                    *c = cut_before_shift(*c, shift)?;
                }
            }
        }
        Some(Threshold { stream, count, op })
    }

    // Erasure lowers a value-producing conditional to a one-shot loop.
    // Each arm must leave that exact loop with no intervening effects.
    fn arms(&self, flag: &Place, stmt: &Stmt) -> Option<(Vec<&'a Stmt>, Vec<&'a Stmt>)> {
        let Loop(label, body) = stmt else { return None };
        let branch = self.facts.flat(*body)?;
        let [Stmt::If(Read(cond), yes, no)] = branch.as_slice() else {
            return None;
        };
        if flag != cond {
            return None;
        }
        let arm = |id| {
            let mut ops = self.facts.flat(id)?;
            matches!(ops.pop()?,Stmt::Break(l) if l==label).then_some(ops)
        };
        Some((arm(*yes)?, arm(*no)?))
    }

    fn weights(
        &mut self,
        test: &Stmt,
        branch: &Stmt,
        sample: &Place,
        weight: &Place,
        cuts: &mut Vec<(u32, u32)>,
    ) -> Option<u32> {
        let Assign(flag, Prim(Op::Lt, Overflow::Checked, Read(src), U32(cut))) = test else {
            return None;
        };
        if sample != src || cuts.len() >= 8 || cuts.last().is_some_and(|(prev, _)| prev >= cut) {
            return None;
        }
        self.fresh(flag)?;
        let (yes, no) = self.arms(flag, branch)?;
        let [Assign(out, Use(U32(value)))] = yes.as_slice() else {
            return None;
        };
        if out != weight {
            return None;
        }
        cuts.push((*cut, *value));
        match no.as_slice() {
            [Assign(dst, Use(U32(last)))] if dst == weight => Some(*last),
            [test, branch] => self.weights(test, branch, sample, weight, cuts),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cut_must_fit_before_projection() {
        assert_eq!(cut_before_shift(0, 0), None);
        assert_eq!(cut_before_shift(255, 24), Some(0xff00_0000));
        assert_eq!(cut_before_shift(256, 24), None);
        assert_eq!(cut_before_shift(1, 32), None);
        assert_eq!(cut_before_shift(u32::MAX, 0), Some(u32::MAX));
    }
}
