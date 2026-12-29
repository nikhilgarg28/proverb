//! The choice of a frame. Nothing here is trusted: [`super::check`] tests
//! what comes out.
use super::{Claim, Frame, Function, Set, Shape, Slot, Step, block_starts};

/// What is used, and what is lent, where each block starts.
struct Flow {
    values: Vec<Set>,
    slots: Vec<Set>,
    lent: Vec<Set>,
}

/// A frame for `f`, in which slots share bytes where they may. The slots that
/// are needed at the most waits come first, so that a wait which needs little
/// keeps little.
///
/// `f` is well formed: its indices are in range, it ends with a jump or a
/// return, and its slots together are smaller than 2 GiB. If a value is used after a waiting call, or a slot before it is
/// written, there is no good frame, and `check` refuses this one.
pub fn place(f: &Function) -> Frame {
    let starts = block_starts(&f.steps);
    let mut block_at = vec![0; f.steps.len()];
    for (b, &s) in starts.iter().enumerate() {
        block_at[s as usize] = b;
    }
    let blocks: Vec<Block> = (0..starts.len())
        .map(|b| {
            let first = starts[b] as usize;
            let end = starts.get(b + 1).map_or(f.steps.len(), |&n| n as usize);
            let next = match &f.steps[end - 1] {
                Step::Jump { targets, .. } => {
                    targets.iter().map(|&t| block_at[t as usize]).collect()
                }
                Step::Return { .. } => vec![],
                _ => vec![b + 1],
            };
            Block { first, end, next }
        })
        .collect();
    let flow = flow(f, &blocks);

    // Which slots may not share bytes, and which each wait keeps.
    let slots = f.slots.len();
    let mut apart = vec![Set::new(slots); slots];
    let mut kept: Vec<Set> = vec![];
    for (b, block) in blocks.iter().enumerate() {
        let lent = lent_at_calls(f, block, &flow.lent[b]);
        let from = kept.len();
        walk_back(f, block, &flow, lent, |step, live, lent| match step {
            Step::Store { slot, .. } => {
                apart[*slot as usize].add(live);
            }
            Step::Call { waits, .. } => {
                let mut needed = live.clone();
                needed.add(lent);
                for s in lent.iter() {
                    apart[s as usize].add(&needed);
                }
                if *waits {
                    kept.push(needed);
                }
            }
            _ => {}
        });
        kept[from..].reverse();
    }
    for s in 0..slots {
        for t in apart[s].iter().collect::<Vec<_>>() {
            apart[t as usize].insert(s as Slot);
        }
    }

    let mut at_waits = vec![0u32; slots];
    for needed in &kept {
        needed.iter().for_each(|s| at_waits[s as usize] += 1);
    }
    let mut order: Vec<Slot> = (0..slots as Slot).filter(|&s| s != f.link).collect();
    order.sort_by_key(|&s| {
        let shape = f.slots[s as usize];
        (
            std::cmp::Reverse((at_waits[s as usize], shape.align)),
            shape.size,
            s,
        )
    });
    let mut offsets = vec![0u32; slots];
    let mut placed = Set::new(slots);
    placed.insert(f.link);
    for s in order {
        // The first gap that is large enough, among the slots placed so far
        // with which this one can't share.
        let mut taken: Vec<(u32, u32)> = (apart[s as usize].iter())
            .filter(|&t| t != s && placed.has(t))
            .map(|t| {
                (
                    offsets[t as usize],
                    offsets[t as usize] + f.slots[t as usize].size,
                )
            })
            .collect();
        taken.sort_unstable();
        let Shape { size, align } = f.slots[s as usize];
        let mut at = 0u32;
        for (start, end) in taken {
            if at + size <= start {
                break;
            }
            at = at.max(end.next_multiple_of(align.max(1)));
        }
        offsets[s as usize] = at;
        placed.insert(s);
    }

    let end = |s: Slot| offsets[s as usize] + f.slots[s as usize].size;
    let extents = kept
        .iter()
        .map(|n| n.iter().map(end).max().unwrap_or(0))
        .collect();
    let claims = (0..blocks.len())
        .map(|b| Claim {
            values: flow.values[b].iter().collect(),
            slots: flow.slots[b].iter().collect(),
            lent: flow.lent[b].iter().collect(),
        })
        .collect();
    Frame {
        offsets,
        extents,
        claims,
    }
}

struct Block {
    first: usize,
    end: usize,
    /// The blocks that may come next.
    next: Vec<usize>,
}

/// The least sets that fit each other.
fn flow(f: &Function, blocks: &[Block]) -> Flow {
    let mut flow = Flow {
        values: vec![Set::new(f.values.len()); blocks.len()],
        slots: vec![Set::new(f.slots.len()); blocks.len()],
        lent: vec![Set::new(f.slots.len()); blocks.len()],
    };
    // Loans go forwards. A block is looked at again when one is added.
    let mut again: Vec<usize> = (0..blocks.len()).rev().collect();
    let mut waiting = vec![true; blocks.len()];
    while let Some(b) = again.pop() {
        waiting[b] = false;
        let mut lent = flow.lent[b].clone();
        for step in &f.steps[blocks[b].first..blocks[b].end] {
            loans(step, &mut lent);
        }
        for &n in &blocks[b].next {
            if flow.lent[n].add(&lent) && !std::mem::replace(&mut waiting[n], true) {
                again.push(n);
            }
        }
    }
    // Uses go backwards.
    let mut before = vec![vec![]; blocks.len()];
    for (b, block) in blocks.iter().enumerate() {
        block.next.iter().for_each(|&n| before[n].push(b));
    }
    let lent: Vec<_> = (blocks.iter().zip(&flow.lent))
        .map(|(b, l)| lent_at_calls(f, b, l))
        .collect();
    let mut again: Vec<usize> = (0..blocks.len()).collect();
    let mut waiting = vec![true; blocks.len()];
    while let Some(b) = again.pop() {
        waiting[b] = false;
        let (values, slots) = walk_back(f, &blocks[b], &flow, lent[b].clone(), |_, _, _| {});
        if flow.values[b].add(&values) | flow.slots[b].add(&slots) {
            for &p in &before[b] {
                if !std::mem::replace(&mut waiting[p], true) {
                    again.push(p);
                }
            }
        }
    }
    flow
}

fn loans(step: &Step, lent: &mut Set) {
    match step {
        Step::Lend(s) => lent.insert(*s),
        Step::Begin(s) | Step::Unlend(s) => lent.remove(*s),
        _ => {}
    }
}

/// What may be lent at each call of the block.
fn lent_at_calls(f: &Function, block: &Block, at_start: &Set) -> Vec<Set> {
    let mut lent = at_start.clone();
    let mut out = vec![];
    for step in &f.steps[block.first..block.end] {
        loans(step, &mut lent);
        if let Step::Call { .. } = step {
            out.push(lent.clone());
        }
    }
    out
}

/// Go through a block from its end. `see` gets each step with the slots that
/// are used after it and, at a call, those that are lent. The result is what
/// is used where the block starts.
fn walk_back(
    f: &Function,
    block: &Block,
    flow: &Flow,
    mut lent: Vec<Set>,
    mut see: impl FnMut(&Step, &Set, &Set),
) -> (Set, Set) {
    let mut values = Set::new(f.values.len());
    let mut slots = Set::new(f.slots.len());
    for &n in &block.next {
        values.add(&flow.values[n]);
        slots.add(&flow.slots[n]);
    }
    let none = Set::default();
    for step in f.steps[block.first..block.end].iter().rev() {
        let called =
            matches!(step, Step::Call { .. }).then(|| lent.pop().expect("one for each call"));
        see(step, &slots, called.as_ref().unwrap_or(&none));
        let (def, uses): (Option<u32>, &[u32]) = match step {
            Step::Compute { def, uses } | Step::Call { def, uses, .. } => (*def, uses),
            Step::Load { def, slot, .. } => {
                slots.insert(*slot);
                (Some(*def), &[])
            }
            Step::Store { slot, at, value } => {
                if *at == 0 && f.values[*value as usize] == f.slots[*slot as usize].size {
                    slots.remove(*slot);
                }
                (None, std::slice::from_ref(value))
            }
            Step::Begin(s) => {
                slots.remove(*s);
                (None, &[])
            }
            Step::Lend(_) | Step::Unlend(_) => (None, &[]),
            Step::Jump { uses, .. } => (None, uses),
            Step::Return { uses } => {
                slots.insert(f.link);
                (None, uses)
            }
        };
        if let Some(lent) = called {
            slots.add(&lent);
        }
        def.iter().for_each(|&v| values.remove(v));
        uses.iter().for_each(|&v| values.insert(v));
    }
    (values, slots)
}
