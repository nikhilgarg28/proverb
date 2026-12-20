//! Release selection and legality checks. No cost heuristic licenses dropping operations or
//! attaching semantic flags. LLVM still decides which calls it can reuse.
use proverb_codegen::native_layout::Layout;
use proverb_erase::*;
use std::collections::BTreeMap;

use super::lower::LoopPolicy;
use proverb_codegen::optimize::{
    Diffusion, Fill, Plan, Reduction, Sad, Sample, Stream, ThresholdOp, WindowInput, WindowOp,
};

#[derive(Clone, Copy)]
pub(super) enum Source<'a> {
    Words(LocalId),
    Affine(&'a Fill, LocalId),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Mapping {
    Permute { shift: u32, weights: [u32; 16] },
    Changes(u32),
}

// Index by the shortest high-bit prefix that distinguishes every cut.
// An uneven partition repeats the weight in adjacent table slots. LLVM's
// permvar uses four low index bits, so the table must fit one register.
fn mapping(op: &ThresholdOp) -> Option<Mapping> {
    match op {
        ThresholdOp::Changes(cut) => Some(Mapping::Changes(*cut)),
        ThresholdOp::Weights(cuts, last) => {
            let shift = cuts.iter().map(|(cut, _)| cut.trailing_zeros()).min()?;
            if !(28..32).contains(&shift) {
                return None;
            }
            let weights = std::array::from_fn(|slot| {
                let value = (slot as u32) << shift;
                cuts.iter()
                    .find(|(cut, _)| value < *cut)
                    .map_or(*last, |&(_, v)| v)
            });
            Some(Mapping::Permute { shift, weights })
        }
    }
}

pub(super) const WIDTH: usize = 64;
#[derive(Clone, Copy)]
pub(super) enum WindowSource<'a> {
    Affine(&'a Fill, LocalId, u32),
    Samples(Sample),
}

// Each lane sees at most ceil(count/WIDTH) windows. Bound both the
// pre-shift numerator and every partial sum before narrowing.
fn fits_u16(weights: &[u32], shift: u32, count: u64) -> bool {
    let max = weights.iter().map(|&w| u64::from(w)).sum::<u64>() * 255;
    shift < 16
        && max <= u16::MAX as u64
        && (max >> shift)
            .checked_mul(count.div_ceil(WIDTH as u64))
            .is_some_and(|n| n <= u16::MAX as u64)
}
#[derive(Clone, Copy)]
pub(super) enum Chosen<'a> {
    Diffusion(&'a Diffusion),
    Window {
        source: WindowSource<'a>,
        op: &'a WindowOp,
        count: u64,
        narrow: bool,
    },
    Threshold {
        source: Source<'a>,
        op: Mapping,
        count: u64,
    },
    Dot {
        fill: &'a Fill,
        seed: LocalId,
    },
    Sad(&'a Sad),
    ByteProduct {
        x: LocalId,
        y: LocalId,
        count: u64,
        vnni: bool,
    },
}
pub(super) struct Strategy<'a> {
    pub policy: LoopPolicy,
    plan: Option<&'a Plan>,
    pub reduction: Option<Chosen<'a>>,
    pub scalar: Option<&'a Function>,
}
impl<'a> Strategy<'a> {
    pub fn use_scalar_fallback(&mut self) {
        if self.reduction.is_none()
            && let Some(body) = self.plan.and_then(|p| p.scalar.as_ref()?.selected())
        {
            self.scalar = Some(body);
            // The replacement has its own statement IDs.
            self.plan = None;
        }
    }

    // A prefix may fall through into the original scalar loop for its tail.
    pub fn prefix(&self, site: StmtId) -> Option<&'a Fill> {
        let LoopPolicy::Avx512 { .. } = self.policy else {
            return None;
        };
        self.plan?.fill(site).filter(|f| f.limit >= 1024)
    }
    // Closed replacements have no scalar remainder. Check exact coverage
    // independently of profitability, even for a previously cached plan.
    fn choose(&self) -> Option<Chosen<'a>> {
        let (bytes, vnni) = match self.policy {
            LoopPolicy::Avx512 { bytes, vnni } => (bytes, vnni),
            LoopPolicy::Avx2 => (true, false),
            _ => return None,
        };
        match self.plan?.reduction.as_ref()? {
            Reduction::Diffusion(d) if bytes && d.count >= 1024 && d.shift < 16 => {
                // Both fixed endpoints are zero. If the filter cannot
                // increase a byte maximum, this holds after every pass.
                let mass: u64 = d.weights.iter().map(|&k| u64::from(k)).sum();
                (mass != 0 && mass <= (1 << d.shift) && mass * 255 <= u16::MAX as u64)
                    .then_some(Chosen::Diffusion(d))
            }
            Reduction::Window(w) if w.count >= 1024 => {
                let source = match w.input {
                    WindowInput::Affine {
                        producer,
                        seed,
                        shift,
                    } => WindowSource::Affine(self.plan?.fill(producer)?, seed, shift),
                    WindowInput::Samples(s) => WindowSource::Samples(s),
                };
                let narrow = bytes
                    && matches!(
                        &w.op, WindowOp::Filter { weights, shift } if fits_u16(weights, *shift, w.count)
                    );
                Some(Chosen::Window {
                    source,
                    op: &w.op,
                    count: w.count,
                    narrow,
                })
            }
            _ if matches!(self.policy, LoopPolicy::Avx2) => None,
            Reduction::Threshold(t) if t.count >= 256 && t.count.is_multiple_of(WIDTH as u64) => {
                let source = match t.stream {
                    Stream::Words(id) => Source::Words(id),
                    Stream::Affine { producer, seed } => {
                        Source::Affine(self.prefix(producer)?, seed)
                    }
                };
                Some(Chosen::Threshold {
                    source,
                    op: mapping(&t.op)?,
                    count: t.count,
                })
            }
            Reduction::Dot(dot) => {
                let fill = self.prefix(dot.producer)?;
                fill.limit
                    .is_multiple_of(WIDTH as u64)
                    .then_some(Chosen::Dot {
                        fill,
                        seed: dot.seed,
                    })
            }
            Reduction::Sad(sad) if bytes && sad.count >= 256 && sad.count.is_multiple_of(64) => {
                Some(Chosen::Sad(sad))
            }
            &Reduction::ByteProduct { x, y, count }
                if bytes && count >= 256 && count.is_multiple_of(128) =>
            {
                Some(Chosen::ByteProduct { x, y, count, vnni })
            }
            _ => None,
        }
    }
}
pub(super) fn select(policy: LoopPolicy, plan: Option<&Plan>) -> Strategy<'_> {
    let mut s = Strategy {
        policy,
        plan,
        reduction: None,
        scalar: None,
    };
    s.reduction = s.choose();
    s
}

// Keep both the analysis and the copies small. All clones are private, take
// the original arguments and preserve every check. Even an imprecise match
// (e.g. a parameter reassigned through a borrow) can only affect cost.
fn small(p: &Program, layouts: &[Layout], f: &Function) -> bool {
    f.linkage.is_internal()
        && (1..=3).contains(&f.params.len())
        && f.statements.len() <= 64
        && f.locals.len() <= 24
        && f.params.iter().all(|a| {
            a.mode == Mode::Value
                && matches!(
                    p.types[f.locals[a.local.0].ty.0],
                    Type::U32 | Type::Integer { .. }
                )
        })
        && f.locals.iter().all(|l| layouts[l.ty.0].size <= 16)
        && !f.statements.iter().any(|s| matches!(s, Stmt::Continue(_)))
}

// Recognize a direct read, one argument evaluation temporary, or a
// proved positive decrement. Ambiguous temporary definitions don't count.
fn offset(f: &Function, slot: usize, args: &[Arg]) -> Option<u128> {
    let Arg::Value(Operand::Read(x)) = &args[slot] else {
        return None;
    };
    let local = x.as_local()?;
    let param = f.params[slot].local;
    if local == param {
        return Some(0);
    }
    let mut defs = f.statements.iter().filter_map(|s| match s {
        Stmt::Assign(dst, v) if dst.as_local() == Some(local) => Some(v),
        _ => None,
    });
    let value = defs.next()?;
    if defs.next().is_some() {
        return None;
    }
    match value {
        Value::Use(Operand::Read(src)) if src.as_local() == Some(param) => Some(0),
        Value::Prim(Op::Sub, Overflow::Proved, Operand::Read(src), step)
            if src.as_local() == Some(param) =>
        {
            match step {
                Operand::U32(n) if *n > 0 => Some(u128::from(*n)),
                Operand::Integer {
                    value: IntegerValue::Unsigned(n),
                    ..
                } if *n > 0 => Some(*n),
                _ => None,
            }
        }
        _ => None,
    }
}

fn recursive(s: &Stmt, id: usize) -> Option<&[Arg]> {
    match s {
        Stmt::Assign(_, Value::Call(callee, args)) if *callee == id => Some(args),
        _ => None,
    }
}

/// For f(x-a, y) and f(x-b, y), expanding both one level may expose
/// two evaluations of f(x-a-b, y). The changing argument can be in any slot.
pub(super) fn expand_siblings(p: &Program, layouts: &[Layout], id: usize) -> bool {
    let f = &p.functions[id];
    if !small(p, layouts, f) || f.statements.iter().filter_map(|s| recursive(s, id)).count() != 2 {
        return false;
    }
    f.statements.iter().any(|s| {
        let Stmt::Block(block) = s else { return false };
        let mut calls = block
            .iter()
            .filter_map(|i| recursive(&f.statements[i.0], id));
        let (Some(a), Some(b)) = (calls.next(), calls.next()) else {
            return false;
        };
        let mut changed = false;
        for slot in 0..f.params.len() {
            match (offset(f, slot, a), offset(f, slot, b)) {
                (Some(0), Some(0)) => (),
                (Some(x), Some(y)) if x > 0 && y > 0 && x != y && !changed => changed = true,
                _ => return false,
            }
        }
        changed
    })
}

/// A small literal argument preserved by one self call and decreased by
/// the others. Route calls through separate bodies so LLVM can propagate
/// the literal across recursion. Keep the generic entry for indirect calls.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Rank {
    slot: usize,
    pub top: u32,
    pub expand: bool,
}

impl Rank {
    pub fn literal(self, args: &[Arg]) -> Option<u32> {
        match args[self.slot] {
            Arg::Value(Operand::U32(n)) if n <= self.top => Some(n),
            _ => None,
        }
    }

    pub fn next(self, f: &Function, args: &[Arg], level: u32) -> Option<u32> {
        level.checked_sub(offset(f, self.slot, args)?.try_into().ok()?)
    }
}

pub(super) fn ranks(p: &Program, layouts: &[Layout], ids: &[usize]) -> BTreeMap<usize, Rank> {
    let mut ranks = BTreeMap::new();
    // At most four families per module, at most seven copies per family.
    for &caller in ids {
        for stmt in &p.functions[caller].statements {
            let Stmt::Assign(_, Value::Call(id, args)) = stmt else {
                continue;
            };
            if *id == caller || args.len() != 2 || ranks.contains_key(id) {
                continue;
            }
            for (slot, arg) in args.iter().enumerate() {
                if let Arg::Value(Operand::U32(top @ 1..=3)) = arg
                    && let Some(rank) = candidate(p, layouts, *id, slot, *top)
                {
                    ranks.insert(*id, rank);
                    if ranks.len() == 4 {
                        return ranks;
                    }
                    break;
                }
            }
        }
    }
    ranks
}

fn candidate(p: &Program, layouts: &[Layout], id: usize, slot: usize, top: u32) -> Option<Rank> {
    let f = &p.functions[id];
    if !small(p, layouts, f) {
        return None;
    }
    let (mut same, mut down) = (0, 0);
    let mut expand = false;
    for rec in f.statements.iter().filter_map(|s| recursive(s, id)) {
        match offset(f, slot, rec)? {
            0 => same += 1,
            1 => {
                down += 1;
                // Leave independent reductions to LLVM's tail-recursion
                // elimination. Expand once for a nested recurrence.
                expand |= offset(f, 1 - slot, rec) != Some(0);
            }
            _ => return None,
        }
    }
    (same == 1 && (1..=2).contains(&down)).then_some(Rank { slot, top, expand })
}

/// Baseline x86-64 often unrolls these loops only twice. More iterations
/// expose independent products of the same input after reassociation.
/// This only requests unrolling. LLVM must establish any simplifications.
pub(super) fn affine_fill(p: &Program, f: &Function, block: &[StmtId]) -> bool {
    let Some((last, body)) = block.split_last() else {
        return false;
    };
    if body.len() > 20 || !matches!(f.statements[last.0], Stmt::Continue(_)) {
        return false;
    }
    let mut body = body
        .iter()
        .map(|i| &f.statements[i.0])
        .filter(|s| !matches!(s, Stmt::End(_)));
    let (
        Some(Stmt::Assign(product, mul)),
        Some(Stmt::Assign(sum, add)),
        Some(Stmt::Assign(state, Value::Use(Operand::Read(next)))),
    ) = (body.next(), body.next(), body.next())
    else {
        return false;
    };
    if state.as_local().is_none()
        || next != sum
        || proverb_codegen::optimize::wrapping_constant(p, mul, Op::Mul, state).is_none()
        || proverb_codegen::optimize::wrapping_constant(p, add, Op::Add, product).is_none()
    {
        return false;
    }
    let (
        Some(Stmt::Assign(index, Value::Use(Operand::Read(updated)))),
        Some(Stmt::Assign(
            tmp,
            Value::Prim(
                Op::Add,
                Overflow::Proved,
                Operand::Read(i),
                Operand::Integer {
                    value: IntegerValue::Unsigned(1),
                    ..
                },
            ),
        )),
    ) = (body.next_back(), body.next_back())
    else {
        return false;
    };
    if i != index || tmp != updated || index.as_local().is_none() {
        return false;
    }
    let mut output = state;
    let mut store = None;
    for stmt in body {
        match stmt {
            Stmt::Assign(dst, Value::Prim(Op::Shr, _, Operand::Read(src), Operand::U32(_)))
                if src == state && store.is_none() =>
            {
                output = dst
            }
            Stmt::Assign(dst, Value::Use(Operand::Read(src))) => {
                if dst.as_local().is_some() {
                    continue;
                }
                let (Root::Local(a), [Proj::Element(Index::Local(i))]) =
                    (dst.root, dst.path.as_slice())
                else {
                    return false;
                };
                if store.is_some()
                    || src != output
                    || !matches!(p.types[f.locals[a.0].ty.0], Type::Array(_, 256..))
                {
                    return false;
                }
                store = Some(*i);
            }
            _ => return false,
        }
    }
    store == index.as_local()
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
    fn window_lane_bounds_cover_the_numerator_and_accumulator() {
        assert!(fits_u16(&[1, 2, 1], 2, 64 * 257));
        assert!(!fits_u16(&[1, 2, 1], 2, 64 * 257 + 1));
        assert!(fits_u16(&[1, 256], 15, 1024));
        assert!(!fits_u16(&[1, 257], 15, 1024));
        assert!(!fits_u16(&[1, 1], 16, 1024));
        assert!(!fits_u16(&[u32::MAX; 7], 3, 1024));
        assert!(!fits_u16(&[1, 1], 1, u64::MAX - 63));
    }

    #[test]
    fn register_tables_match_every_interval_including_unequal_bins() {
        for bits in 1..=4 {
            let size = 1u32 << (32 - bits);
            let cuts = (1..(1 << bits))
                .step_by(2)
                .map(|n| (n * size, n * 17))
                .collect::<Vec<_>>();
            let op = ThresholdOp::Weights(cuts.clone(), u32::MAX);
            let Some(Mapping::Permute { shift, weights }) = mapping(&op) else {
                panic!("missing permutation")
            };
            for sample in [0, u32::MAX]
                .into_iter()
                .chain(cuts.iter().flat_map(|&(c, _)| [c - 1, c, c + 1]))
            {
                let expected = cuts
                    .iter()
                    .find(|(c, _)| sample < *c)
                    .map_or(u32::MAX, |&(_, w)| w);
                assert_eq!(weights[(sample >> shift) as usize], expected);
            }
        }
        assert!(mapping(&ThresholdOp::Weights(vec![(1 << 27, 1)], 2)).is_none());
    }

    #[test]
    fn byte_products_require_full_blocks_and_target_support_on_every_use() {
        let choose = |count, policy| {
            let mut plan = Plan::default();
            plan.reduction = Some(Reduction::ByteProduct {
                x: LocalId(0),
                y: LocalId(1),
                count,
            });
            select(policy, Some(&plan)).reduction.map(|chosen| {
                let Chosen::ByteProduct { vnni, .. } = chosen else {
                    panic!("unexpected reduction")
                };
                vnni
            })
        };
        let bw = LoopPolicy::Avx512 {
            bytes: true,
            vnni: false,
        };
        for n in [0, 128, 255, 257, 320, 383] {
            assert_eq!(choose(n, bw), None);
        }
        assert_eq!(choose(256, LoopPolicy::Default), None);
        assert_eq!(
            choose(
                256,
                LoopPolicy::Avx512 {
                    bytes: false,
                    vnni: false
                }
            ),
            None
        );
        assert_eq!(choose(256, bw), Some(false));
        assert_eq!(
            choose(
                384,
                LoopPolicy::Avx512 {
                    bytes: true,
                    vnni: true
                }
            ),
            Some(true)
        );
    }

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
    fn distinguish_invariant_arguments_from_small_recursive_ranks() {
        let local = |i| Place::local(LocalId(i));
        let read = |i| Operand::Read(local(i));
        let sub = |i, n| {
            Stmt::Assign(
                local(i),
                Value::Prim(Op::Sub, Overflow::Proved, read(1), Operand::U32(n)),
            )
        };
        let call = |dst, x, y| {
            Stmt::Assign(
                local(dst),
                Value::Call(0, vec![Arg::Value(x), Arg::Value(y)]),
            )
        };
        let mut f = Function {
            name: "cost".into(),
            linkage: Linkage::Internal,
            params: (0..2)
                .map(|i| Param {
                    local: LocalId(i),
                    mode: Mode::Value,
                })
                .collect(),
            result: TypeId(0),
            locals: vec![
                Local {
                    name: String::new(),
                    ty: TypeId(0)
                };
                7
            ],
            body: Some(StmtId(6)),
            statements: vec![
                Stmt::Assign(local(2), Value::Use(read(0))),
                sub(3, 1),
                call(4, read(2), read(3)),
                sub(5, 4),
                call(6, read(0), read(5)),
                Stmt::Return(read(6)),
                Stmt::Block((0..6).map(StmtId).collect()),
            ],
        };
        let mut p = Program {
            types: vec![Type::U32],
            functions: vec![f.clone()],
            ..Program::default()
        };
        let layout = layouts(&p).unwrap();
        assert!(expand_siblings(&p, &layout, 0));
        p.functions[0].statements[4] = call(6, read(4), read(5));
        assert!(!expand_siblings(&p, &layout, 0));

        // Same parameter carried into one self-call, reduced in the other.
        p.functions[0].statements[4] = call(6, read(4), read(1));
        f.statements = vec![call(4, read(0), Operand::U32(3))];
        p.functions.push(f);
        let rank = ranks(&p, &layout, &[0, 1])[&0];
        assert_eq!(
            rank,
            Rank {
                slot: 1,
                top: 3,
                expand: false
            }
        );
        let down = recursive(&p.functions[0].statements[2], 0).unwrap();
        assert_eq!(rank.next(&p.functions[0], down, 2), Some(1));
        assert_eq!(rank.next(&p.functions[0], down, 0), None);
        assert_eq!(rank.literal(down), None);
        p.functions[0].statements[2] = call(4, Operand::U32(1), read(3));
        assert!(ranks(&p, &layout, &[0, 1])[&0].expand);
        for other in [read(1), Operand::U32(0), Operand::U32(4)] {
            p.functions[1].statements[0] = call(4, read(0), other);
            assert!(ranks(&p, &layout, &[0, 1]).is_empty());
        }
        p.functions[1].statements[0] = call(4, read(0), Operand::U32(2));
        p.functions[0].statements[1] = sub(3, 2);
        assert!(ranks(&p, &layout, &[0, 1]).is_empty());
    }

    #[test]
    fn unroll_only_affine_fills_with_a_matching_unit_step() {
        let local = |i| Place::local(LocalId(i));
        let read = |i| Operand::Read(local(i));
        let mut p = Program {
            types: vec![Type::U32, Type::Array(TypeId(0), 512)],
            ..Program::default()
        };
        let mut f = Function {
            name: "fill".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            body: None,
            locals: vec![
                Local {
                    name: String::new(),
                    ty: TypeId(0)
                };
                6
            ],
            statements: vec![
                Stmt::Assign(
                    local(1),
                    Value::Prim(Op::Mul, Overflow::Wrapping, read(0), Operand::U32(53)),
                ),
                Stmt::Assign(
                    local(2),
                    Value::Prim(Op::Add, Overflow::Wrapping, read(1), Operand::U32(17)),
                ),
                Stmt::Assign(local(0), Value::Use(read(2))),
                Stmt::Assign(
                    local(3).element(Index::Local(LocalId(4))),
                    Value::Use(read(0)),
                ),
                Stmt::Assign(
                    local(5),
                    Value::Prim(
                        Op::Add,
                        Overflow::Proved,
                        read(4),
                        Operand::Integer {
                            bits: 64,
                            signed: false,
                            value: IntegerValue::Unsigned(1),
                        },
                    ),
                ),
                Stmt::Assign(local(4), Value::Use(read(5))),
                Stmt::Continue(0),
            ],
        };
        f.locals[3].ty = TypeId(1);
        let block = (0..7).map(StmtId).collect::<Vec<_>>();
        assert!(affine_fill(&p, &f, &block));
        for omitted in [3, 4, 5, 6] {
            let mut shortened = block.clone();
            shortened.remove(omitted);
            assert!(!affine_fill(&p, &f, &shortened));
        }
        p.types[1] = Type::Array(TypeId(0), 16);
        assert!(!affine_fill(&p, &f, &block));
        p.types[1] = Type::Array(TypeId(0), 512);
        f.statements[0] = Stmt::Assign(
            local(1),
            Value::Prim(Op::Mul, Overflow::Checked, read(0), Operand::U32(53)),
        );
        assert!(!affine_fill(&p, &f, &block));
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
