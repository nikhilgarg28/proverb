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

impl Window {
    /// For an interleaved reduction each lane sees at most ceil(count/lanes)
    /// samples. Both the numerator and the partial sum must fit.
    pub fn fits_u16(&self, lanes: u64) -> bool {
        let WindowOp::Filter { weights, shift } = &self.op else {
            return false;
        };
        if lanes == 0 || *shift >= 16 || weights.len() > TAPS {
            return false;
        }
        let max = weights.iter().map(|&w| u64::from(w)).sum::<u64>() * 255;
        max <= u16::MAX as u64
            && (max >> shift)
                .checked_mul(self.count.div_ceil(lanes))
                .is_some_and(|n| n <= u16::MAX as u64)
    }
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
    fn new(array: LocalId, i: LocalId) -> Self {
        Self {
            array,
            offsets: vec![(i, 0)],
            values: Vec::new(),
            furthest: 0,
        }
    }

    fn bind(&mut self, p: &Program, i: LocalId, id: LocalId, expr: &Value) -> Option<()> {
        match expr {
            Prim(Op::Add, Overflow::Proved, Read(x), k) if x.as_local() == Some(i) => {
                let k = word(k)?;
                if k >= TAPS as u64 {
                    return None;
                }
                self.offsets.push((id, k as usize));
            }
            _ => {
                let v = self.value(p, expr)?;
                self.values.push((id, v));
            }
        }
        Some(())
    }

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
        let mut terms = Terms::new(array, i);
        let mut saved = false;
        for stmt in prefix {
            let Assign(place, expr) = stmt else {
                return None;
            };
            let id = self.fresh(place)?;
            if matches!(expr,Use(Read(x)) if x == sum && place == acc) {
                saved = true;
            } else {
                terms.bind(self.p, i, id, expr)?;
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

pub struct Diffusion {
    pub input: Sample,
    pub count: u64,
    pub passes: u64,
    pub weights: [u32; 3],
    pub shift: u32,
}

impl Diffusion {
    /// Endpoints are zero. A non-expanding filter preserves the byte
    /// maximum by induction, including every intermediate pass.
    pub fn fits_u16(&self) -> bool {
        let mass: u64 = self.weights.iter().map(|&k| u64::from(k)).sum();
        self.shift < 16 && mass != 0 && mass <= (1 << self.shift) && mass * 255 <= u16::MAX as u64
    }
}

impl Match<'_> {
    // Each pair of steps reads one private row and writes the other.
    // The untouched endpoints of both rows must remain zero throughout.
    pub(super) fn diffusion(mut self, top: &[&Stmt]) -> Option<Diffusion> {
        let [
            Assign(data, Value::ArrayRepeat(U32(0))),
            Assign(index, Use(start)),
            producer,
            Assign(sum, Use(U32(0))),
            Assign(reset, Use(z)),
            Assign(scratch, Value::ArrayRepeat(U32(0))),
            boundaries @ ..,
            Assign(pass, Use(initial)),
            rounds,
            Assign(final_index, Use(zero)),
            consumer,
            Stmt::Return(Read(ret)),
        ] = top
        else {
            return None;
        };
        if reset != index
            || final_index != index
            || ret != sum
            || [start, z, initial, zero].iter().any(|x| word(x) != Some(0))
        {
            return None;
        }
        let i = self.fresh(index)?;
        let a = self.fresh(data)?;
        let b = self.fresh(scratch)?;
        let p = self.fresh(pass)?;
        self.fresh(sum)?;
        let (count, ops) = self.counted(producer, i)?;
        if !(3..=u32::MAX as u64).contains(&count) || self.array(b, count)? != &Type::U32 {
            return None;
        }
        let input = self.producer(ops, a, i, count)?;
        if boundaries.len() != 6 {
            return None;
        }
        for (store, idx) in boundaries.as_chunks::<3>().0.iter().zip([0, count - 1]) {
            let [
                Assign(old, Use(Read(read))),
                Assign(dst, Use(U32(0))),
                Assign(discard, Use(Read(prev))),
            ] = store
            else {
                return None;
            };
            if old != prev
                || read != dst
                || dst.root != Root::Local(a)
                || dst.path.as_slice() != [Proj::Element(Index::Literal(idx))]
            {
                return None;
            }
            self.fresh(old)?;
            self.fresh(discard)?;
        }
        let (pairs, body) = self.counted(rounds, p)?;
        let [Assign(x, Use(z1)), first, Assign(y, Use(z2)), second] = body else {
            return None;
        };
        if pairs == 0 || x != index || y != index || word(z1)? != 0 || word(z2)? != 0 {
            return None;
        }
        let (weights, shift) = self.stencil(first, i, a, b, count)?;
        if self.stencil(second, i, b, a, count)? != (weights, shift) {
            return None;
        }
        let (n, ops) = self.counted(consumer, i)?;
        let [
            Assign(save, Use(Read(acc))),
            Assign(tmp, add),
            Assign(out, Use(Read(v))),
        ] = ops
        else {
            return None;
        };
        let (Read(lhs), Read(rhs)) = wrapping(self.p, add, Op::Add)? else {
            return None;
        };
        if n != count
            || acc != sum
            || out != sum
            || save != lhs
            || v != tmp
            || element(rhs, i)? != a
        {
            return None;
        }
        self.fresh(save)?;
        self.fresh(tmp)?;
        Some(Diffusion {
            input,
            count,
            passes: pairs.checked_mul(2)?,
            weights,
            shift,
        })
    }

    fn stencil(
        &mut self,
        stmt: &Stmt,
        i: LocalId,
        from: LocalId,
        to: LocalId,
        count: u64,
    ) -> Option<([u32; 3], u32)> {
        let (n, ops) = self.counted(stmt, i)?;
        let [
            prefix @ ..,
            Assign(pixel, Prim(Op::Shr, Overflow::Wrapping, Read(value), U32(shift))),
            Assign(old, Use(Read(read))),
            Assign(dst, Use(Read(v))),
            Assign(discard, Use(Read(prev))),
        ] = ops
        else {
            return None;
        };
        if n != count - 2 || old != prev || dst != read || pixel != v || *shift >= 32 {
            return None;
        }
        for slot in [old, discard, pixel] {
            self.fresh(slot)?;
        }
        let mut terms = Terms::new(from, i);
        for op in prefix {
            let Assign(place, expr) = op else {
                return None;
            };
            terms.bind(self.p, i, self.fresh(place)?, expr)?;
        }
        let weights = terms.read(value)?;
        if terms.furthest != 2
            || !terms
                .offsets
                .iter()
                .any(|&(slot, k)| k == 1 && element(dst, slot) == Some(to))
        {
            return None;
        }
        Some(([weights[0], weights[1], weights[2]], *shift))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Sample {
        Sample {
            input: Input::Bytes(LocalId(0)),
            projection: None,
        }
    }

    fn filter(weights: &[u32], shift: u32, count: u64) -> Window {
        Window {
            input: WindowInput::Samples(sample()),
            count,
            op: WindowOp::Filter {
                weights: weights.to_vec(),
                shift,
            },
        }
    }

    #[test]
    fn window_lane_bounds_cover_the_numerator_and_accumulator() {
        let fits_u16 = |weights: &[u32], shift, count| filter(weights, shift, count).fits_u16(64);
        let w = filter(&[1, 2, 1], 2, 257 * 4);
        assert!(w.fits_u16(4));
        assert!(!w.fits_u16(3));
        assert!(!w.fits_u16(0));
        assert!(fits_u16(&[1, 2, 1], 2, 64 * 257));
        assert!(!fits_u16(&[1, 2, 1], 2, 64 * 257 + 1));
        assert!(fits_u16(&[1, 256], 15, 1024));
        assert!(!fits_u16(&[1, 257], 15, 1024));
        assert!(!fits_u16(&[1, 1], 16, 1024));
        assert!(!fits_u16(&[u32::MAX; 7], 3, 1024));
        assert!(!fits_u16(&[1, 1], 1, u64::MAX - 63));
    }

    #[test]
    fn repeated_filter_must_preserve_the_byte_bound() {
        let fits = |weights, shift| {
            Diffusion {
                input: sample(),
                count: 100,
                passes: 10,
                weights,
                shift,
            }
            .fits_u16()
        };
        assert!(fits([1, 2, 1], 2));
        assert!(!fits([1, 3, 1], 2));
        assert!(fits([1, 255, 1], 9));
        assert!(!fits([1, 256, 1], 9));
        assert!(!fits([1, 1, 1], 16));
    }
}
