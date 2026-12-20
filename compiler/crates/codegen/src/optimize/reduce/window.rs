//! Closed reductions over adjacent samples of a private, fully defined array.
//! Only read-only windows with a constant, in-bounds footprint are eligible.
use super::*;

#[derive(Clone, Copy)]
pub enum WindowInput {
    Affine {
        producer: StmtId,
        seed: LocalId,
        shift: u32,
    },
    Samples(Sample),
}

pub enum WindowOp {
    Peaks,
    Filter { weights: Vec<u32>, shift: u32 },
}

pub struct Window {
    pub input: WindowInput,
    pub count: u64,
    pub op: WindowOp,
}

const TAPS: usize = 7;
type Coefficients = [u32; TAPS];

// Each accepted temporary is a linear combination of at most seven
// samples. Keep counter offsets separate from arithmetic on sample values.
struct Terms {
    array: LocalId,
    offsets: Vec<(LocalId, usize)>,
    values: Vec<(LocalId, Coefficients)>,
    furthest: usize,
}

impl Terms {
    fn read(&mut self, p: &Place) -> Option<Coefficients> {
        if let Some(id) = p.as_local() {
            return self
                .values
                .iter()
                .find(|(slot, _)| *slot == id)
                .map(|(_, v)| *v);
        }
        let (_, k) = self
            .offsets
            .iter()
            .find(|(idx, _)| element(p, *idx) == Some(self.array))?;
        self.furthest = self.furthest.max(*k);
        let mut result = [0; TAPS];
        result[*k] = 1;
        Some(result)
    }
    fn value(&mut self, p: &Program, v: &Value) -> Option<Coefficients> {
        if let Use(Read(source)) = v {
            return self.read(source);
        }
        if let Some((Read(a), Read(b))) = wrapping(p, v, Op::Add) {
            let mut lhs = self.read(a)?;
            for (x, y) in lhs.iter_mut().zip(self.read(b)?) {
                *x = x.checked_add(y)?;
            }
            return Some(lhs);
        }
        let (Read(a), U32(k)) = wrapping(p, v, Op::Mul)? else {
            return None;
        };
        let mut weights = self.read(a)?;
        for x in &mut weights {
            *x = x.checked_mul(*k)?;
        }
        Some(weights)
    }
}

impl Match<'_> {
    pub(super) fn window(mut self, top: &[&Stmt]) -> Option<Window> {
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
        let [Assign(a, Value::ArrayRepeat(U32(_))), ..] = init else {
            return None;
        };
        if ret != sum || word(zero)? != 0 {
            return None;
        }
        let array = a.as_local()?;
        self.fresh(sum)?;
        let i = self.fresh(index)?;
        let (limit, ops) = self.counted(consumer, i)?;
        let (op, span) = if matches!(ops.last(), Some(Loop(..))) {
            self.peaks(ops, array, i, sum)?;
            (WindowOp::Peaks, 2)
        } else {
            let (weights, shift) = self.filter(ops, array, i, sum)?;
            let span = weights.len() - 1;
            (WindowOp::Filter { weights, shift }, span)
        };
        let count = limit.checked_add(span as u64)?;
        // Validate every access, including reads on short-circuited paths,
        // before replacing the consumer by unconditional vector operations.
        if self.array(array, count)? != &Type::U32 {
            return None;
        }
        let input = match init {
            [
                Assign(_, Value::ArrayRepeat(U32(0))),
                Assign(idx, Use(start)),
                producer,
            ] if idx == index && word(start)? == 0 => {
                self.fresh(a)?;
                let (n, body) = self.counted(producer, i)?;
                if n != count || n > u32::MAX as u64 {
                    return None;
                }
                WindowInput::Samples(self.producer(body, array, i, count)?)
            }
            _ => {
                let (producer, seed, shift) = self.affine_input(init, array, i, count)?;
                if shift < 24 {
                    return None;
                }
                WindowInput::Affine {
                    producer,
                    seed,
                    shift,
                }
            }
        };
        Some(Window { input, count, op })
    }

    fn filter(
        &mut self,
        ops: &[&Stmt],
        array: LocalId,
        i: LocalId,
        sum: &Place,
    ) -> Option<(Vec<u32>, u32)> {
        let [
            prefix @ ..,
            Assign(pixel, Prim(Op::Shr, Overflow::Wrapping, Read(value), U32(shift))),
            Assign(tmp, add),
            Assign(dst, Use(Read(v))),
        ] = ops
        else {
            return None;
        };
        let (Read(acc), Read(term)) = wrapping(self.p, add, Op::Add)? else {
            return None;
        };
        if dst != sum || v != tmp || term != pixel || *shift >= 32 {
            return None;
        }
        self.fresh(tmp)?;
        self.fresh(pixel)?;
        let mut terms = Terms {
            array,
            offsets: vec![(i, 0)],
            values: Vec::new(),
            furthest: 0,
        };
        let mut saved = false;
        for stmt in prefix {
            let Assign(place, expr) = stmt else {
                return None;
            };
            let id = self.fresh(place)?;
            match expr {
                Use(Read(x)) if x == sum && place == acc => saved = true,
                Prim(Op::Add, Overflow::Proved, Read(x), k) if x.as_local() == Some(i) => {
                    let k = word(k)?;
                    if k >= TAPS as u64 {
                        return None;
                    }
                    terms.offsets.push((id, k as usize));
                }
                _ => {
                    let v = terms.value(self.p, expr)?;
                    terms.values.push((id, v));
                }
            }
        }
        let weights = terms.read(value)?;
        if !saved || terms.furthest < 1 || weights[0] == 0 || weights[terms.furthest] == 0 {
            return None;
        }
        Some((weights[..=terms.furthest].to_vec(), *shift))
    }

    fn peaks(&mut self, ops: &[&Stmt], array: LocalId, i: LocalId, sum: &Place) -> Option<()> {
        let [
            Assign(j, Prim(Op::Add, Overflow::Proved, Read(x), one)),
            Assign(mid, Use(Read(b))),
            Assign(copy, Use(Read(m))),
            Assign(test, Prim(Op::Gt, Overflow::Checked, Read(lhs), Read(a))),
            branch,
        ] = ops
        else {
            return None;
        };
        if word(one)? != 1
            || x.as_local() != Some(i)
            || element(a, i)? != array
            || element(b, self.fresh(j)?)? != array
            || m != mid
            || lhs != copy
        {
            return None;
        }
        for slot in [mid, copy, test] {
            self.fresh(slot)?;
        }
        let (yes, no) = self.arms(test, branch)?;
        let [
            Assign(next, Use(Read(src))),
            Assign(k, Prim(Op::Add, Overflow::Proved, Read(y), two)),
            Assign(flag, Prim(Op::Ge, Overflow::Checked, Read(l), Read(c))),
            inner,
        ] = yes.as_slice()
        else {
            return None;
        };
        if !no.is_empty()
            || src != mid
            || y != x
            || word(two)? != 2
            || l != next
            || element(c, self.fresh(k)?)? != array
        {
            return None;
        }
        self.fresh(next)?;
        self.fresh(flag)?;
        let (take, skip) = self.arms(flag, inner)?;
        let [Assign(tmp, add), Assign(dst, Use(Read(v)))] = take.as_slice() else {
            return None;
        };
        let (Read(acc), U32(1)) = wrapping(self.p, add, Op::Add)? else {
            return None;
        };
        if !skip.is_empty() || tmp != v || acc != sum || dst != sum {
            return None;
        }
        self.fresh(tmp)?;
        Some(())
    }
}
