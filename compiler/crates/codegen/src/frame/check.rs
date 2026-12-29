//! The check of a frame. This is trusted, so it is short, and it computes no
//! fixed point: from the claim at the start of a block follows what holds at
//! each step of the block, and what leaves a block must fit the claim where
//! it goes.
use super::{Claim, Frame, Function, Set, Slot, Step, Value, block_starts};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refused {
    /// The step at fault.
    pub step: u32,
    pub why: Reason,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reason {
    /// An index is out of range, a list has the wrong length, or the last
    /// step runs into nothing.
    Malformed,
    /// The slot isn't at a multiple of its alignment.
    Misaligned(Slot),
    /// The address of the caller's next piece isn't at the start.
    LinkMoved,
    /// Used from the start of the block on, and not in its claim.
    UnclaimedValue(Value),
    UnclaimedSlot(Slot),
    /// Lent when the block starts, and not in its claim.
    UnclaimedLoan(Slot),
    /// Used at the entry before anything is written to it.
    Unset(Slot),
    /// Used at the entry, and not a parameter.
    NoParameter(Value),
    /// Bytes outside of the slot.
    OutOfSlot(Slot),
    /// Written by the store, or possibly by the call, while the second slot
    /// is needed (`fiber.frame.write`, `fiber.frame.lent`).
    Overlap(Slot, Slot),
    /// A value other than the result is used after a waiting call.
    LostValue(Value),
    /// Needed after a waiting call or lent at it, and in the callee's part.
    PastExtent(Slot),
}

struct Checker<'a> {
    f: &'a Function,
    frame: &'a Frame,
    /// Step to the index of the block that starts there.
    block_at: Vec<u32>,
    starts: Vec<u32>,
}

/// Whether `frame` is one for `f`. Every step is checked, also one that
/// can't be reached.
pub fn check(f: &Function, frame: &Frame) -> Result<(), Refused> {
    let fail = |step: usize, why| {
        Err(Refused {
            step: step as u32,
            why,
        })
    };
    let starts = block_starts(&f.steps);
    let value = |v: Value| (v as usize) < f.values.len();
    let slot = |s: Slot| (s as usize) < f.slots.len();
    let end = |s: usize| frame.offsets[s].checked_add(f.slots[s].size).is_some();
    if frame.offsets.len() != f.slots.len()
        || frame.claims.len() != starts.len()
        || !(0..f.slots.len()).all(end)
        || !slot(f.link)
        || !f.params.iter().all(|&v| value(v))
        || !matches!(
            f.steps.last(),
            Some(Step::Jump { .. } | Step::Return { .. })
        )
        || !frame.claims.iter().all(|c| {
            c.values.iter().all(|&v| value(v)) && c.slots.iter().chain(&c.lent).all(|&s| slot(s))
        })
    {
        return fail(0, Reason::Malformed);
    }
    let mut waits = 0;
    for (i, step) in f.steps.iter().enumerate() {
        let good = match step {
            Step::Compute { def, uses } | Step::Call { def, uses, .. } => {
                def.iter().chain(uses).all(|&v| value(v))
            }
            Step::Load {
                def: v, slot: s, ..
            }
            | Step::Store {
                value: v, slot: s, ..
            } => value(*v) && slot(*s),
            Step::Begin(s) | Step::Lend(s) | Step::Unlend(s) => slot(*s),
            Step::Jump { uses, targets } => {
                uses.iter().all(|&v| value(v))
                    && targets.iter().all(|&t| (t as usize) < f.steps.len())
            }
            Step::Return { uses } => uses.iter().all(|&v| value(v)),
        };
        if !good {
            return fail(i, Reason::Malformed);
        }
        waits += matches!(step, Step::Call { waits: true, .. }) as usize;
    }
    if frame.extents.len() != waits {
        return fail(0, Reason::Malformed);
    }
    for (s, shape) in f.slots.iter().enumerate() {
        if !frame.offsets[s].is_multiple_of(shape.align.max(1)) {
            return fail(0, Reason::Misaligned(s as Slot));
        }
    }
    if frame.offsets[f.link as usize] != 0 {
        return fail(0, Reason::LinkMoved);
    }
    let entry = &frame.claims[0];
    if let Some(&s) = entry.slots.iter().find(|&&s| s != f.link) {
        return fail(0, Reason::Unset(s));
    }
    if let Some(&v) = entry.values.iter().find(|v| !f.params.contains(v)) {
        return fail(0, Reason::NoParameter(v));
    }
    let mut block_at = vec![u32::MAX; f.steps.len()];
    for (b, &s) in starts.iter().enumerate() {
        block_at[s as usize] = b as u32;
    }
    let checker = Checker {
        f,
        frame,
        block_at,
        starts,
    };
    let mut extents = frame.extents.iter();
    for b in 0..checker.starts.len() {
        checker.block(b, &mut extents)?;
    }
    Ok(())
}

impl Checker<'_> {
    fn overlap(&self, s: Slot, t: Slot) -> bool {
        let (o, z) = (&self.frame.offsets, &self.f.slots);
        let (s, t) = (s as usize, t as usize);
        o[s] + z[s].size > o[t] && o[t] + z[t].size > o[s]
    }

    fn block(&self, b: usize, extents: &mut std::slice::Iter<u32>) -> Result<(), Refused> {
        let steps = &self.f.steps;
        let first = self.starts[b] as usize;
        let last = self.starts.get(b + 1).map_or(steps.len(), |&n| n as usize) - 1;
        let claim = &self.frame.claims[b];
        let slots = self.f.slots.len();

        // Forwards: what may be lent at each call, and its extent.
        let mut lent = Set::of(slots, &claim.lent);
        let mut calls = vec![];
        for step in &steps[first..=last] {
            match step {
                Step::Lend(s) => lent.insert(*s),
                Step::Begin(s) | Step::Unlend(s) => lent.remove(*s),
                Step::Call { waits, .. } => {
                    let extent = waits.then(|| *extents.next().expect("counted above"));
                    calls.push((lent.iter().collect::<Vec<_>>(), extent));
                }
                _ => {}
            }
        }

        // What is used where control goes next, and that loans fit there.
        let mut values = Set::new(self.f.values.len());
        let mut live = Set::new(slots);
        let mut leave = |to: usize| {
            let next: &Claim = &self.frame.claims[self.block_at[to] as usize];
            let known = Set::of(slots, &next.lent);
            if let Some(s) = lent.iter().find(|&s| !known.has(s)) {
                return Err(Refused {
                    step: last as u32,
                    why: Reason::UnclaimedLoan(s),
                });
            }
            next.values.iter().for_each(|&v| values.insert(v));
            next.slots.iter().for_each(|&s| live.insert(s));
            Ok(())
        };
        match &steps[last] {
            Step::Jump { targets, .. } => targets.iter().try_for_each(|&t| leave(t as usize))?,
            Step::Return { .. } => {}
            _ => leave(last + 1)?,
        }

        // Backwards: `values` and `live` are what is used after the step.
        for i in (first..=last).rev() {
            self.step(i, &mut values, &mut live, &mut calls)
                .map_err(|why| Refused {
                    step: i as u32,
                    why,
                })?;
        }
        let refuse = |why| {
            Err(Refused {
                step: first as u32,
                why,
            })
        };
        let known = Set::of(self.f.values.len(), &claim.values);
        if let Some(v) = values.iter().find(|&v| !known.has(v)) {
            return refuse(Reason::UnclaimedValue(v));
        }
        let known = Set::of(slots, &claim.slots);
        match live.iter().find(|&s| !known.has(s)) {
            Some(s) => refuse(Reason::UnclaimedSlot(s)),
            None => Ok(()),
        }
    }

    /// Check step `i`, and turn what is used after it into what is used
    /// before it.
    fn step(
        &self,
        i: usize,
        values: &mut Set,
        live: &mut Set,
        calls: &mut Vec<(Vec<Slot>, Option<u32>)>,
    ) -> Result<(), Reason> {
        let size = |s: Slot| self.f.slots[s as usize].size;
        let fits = |s: Slot, at: u32, v: Value| {
            at.checked_add(self.f.values[v as usize])
                .is_some_and(|end| end <= size(s))
        };
        match &self.f.steps[i] {
            Step::Compute { def, uses } => {
                def.iter().for_each(|&v| values.remove(v));
                uses.iter().for_each(|&v| values.insert(v));
            }
            &Step::Load { def, slot, at } => {
                if !fits(slot, at, def) {
                    return Err(Reason::OutOfSlot(slot));
                }
                values.remove(def);
                live.insert(slot);
            }
            &Step::Store { slot, at, value } => {
                if !fits(slot, at, value) {
                    return Err(Reason::OutOfSlot(slot));
                }
                if let Some(t) = live.iter().find(|&t| t != slot && self.overlap(slot, t)) {
                    return Err(Reason::Overlap(slot, t));
                }
                if at == 0 && self.f.values[value as usize] == size(slot) {
                    live.remove(slot);
                }
                values.insert(value);
            }
            Step::Begin(s) => live.remove(*s),
            Step::Lend(_) | Step::Unlend(_) => {}
            Step::Call { def, uses, .. } => {
                let (lent, extent) = calls.pop().expect("one for each call");
                def.iter().for_each(|&v| values.remove(v));
                if let Some(extent) = extent {
                    if let Some(v) = values.iter().next() {
                        return Err(Reason::LostValue(v));
                    }
                    let end = |s: Slot| self.frame.offsets[s as usize] + size(s);
                    if let Some(s) = live
                        .iter()
                        .chain(lent.iter().copied())
                        .find(|&s| end(s) > extent)
                    {
                        return Err(Reason::PastExtent(s));
                    }
                }
                for (n, &s) in lent.iter().enumerate() {
                    let other = live.iter().chain(lent[n + 1..].iter().copied());
                    if let Some(t) = { other }.find(|&t| t != s && self.overlap(s, t)) {
                        return Err(Reason::Overlap(s, t));
                    }
                }
                // The callee may read all that it is lent.
                lent.iter().for_each(|&s| live.insert(s));
                uses.iter().for_each(|&v| values.insert(v));
            }
            Step::Jump { uses, .. } => uses.iter().for_each(|&v| values.insert(v)),
            Step::Return { uses } => {
                uses.iter().for_each(|&v| values.insert(v));
                live.insert(self.f.link);
            }
        }
        Ok(())
    }
}
