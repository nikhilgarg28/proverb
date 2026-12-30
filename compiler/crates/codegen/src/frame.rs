//! The frame of a function that may wait (RFC 0175, `fiber.frame`).
//!
//! What such a function needs after a call that may wait lies in its frame,
//! in the block of the fiber or thread that runs it. [`place`] chooses the
//! frame, so that variables which are never needed at once can share bytes.
//! [`check`] tests the choice by the rules `fiber.frame.write`,
//! `fiber.frame.lent` and `fiber.frame.check`, and trusts nothing that
//! `place` worked out. `lean/Proverb/FiberFrame.lean` proves these rules
//! enough, and `cargo xtask diff-frames` compares the two checkers.
mod check;
mod place;
#[cfg(test)]
mod tests;

pub use check::{Reason, Refused, check};
pub use place::place;

/// A value in a register, by its index in [`Function::values`].
pub type Value = u32;
/// A variable in the frame, by its index in [`Function::slots`].
pub type Slot = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub size: u32,
    /// A power of two.
    pub align: u32,
}

/// One step of a function, before it is cut.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// Anything that touches no variable of the frame.
    Compute {
        def: Option<Value>,
        uses: Vec<Value>,
    },
    /// Read all bytes of `def` from `slot`, from byte `at` on.
    Load {
        def: Value,
        slot: Slot,
        at: u32,
    },
    /// Write all bytes of `value` to `slot`, from byte `at` on.
    Store {
        slot: Slot,
        at: u32,
        value: Value,
    },
    /// `slot` begins its scope. Its contents are undefined, and no loan of an
    /// earlier scope is left.
    Begin(Slot),
    /// The address of `slot` leaves the function.
    Lend(Slot),
    /// All loans of `slot` have ended. It keeps its contents.
    Unlend(Slot),
    /// A call. If `waits`, the function is cut after it: the callee's frame
    /// lies in the block, and only the result is in a register afterwards.
    /// An argument or a result in memory is a slot that is lent at the call.
    Call {
        def: Option<Value>,
        uses: Vec<Value>,
        waits: bool,
    },
    /// Go to one of `targets`, which are indices of steps. No target means
    /// that control never gets past this step.
    Jump {
        uses: Vec<Value>,
        targets: Vec<u32>,
    },
    Return {
        uses: Vec<Value>,
    },
}

/// A function whose last step is a `Jump` or a `Return`.
#[derive(Clone, Debug, Default)]
pub struct Function {
    pub steps: Vec<Step>,
    /// The size of each value in bytes.
    pub values: Vec<u32>,
    pub slots: Vec<Shape>,
    /// The slot with the address of the caller's next piece. The caller
    /// writes it, and every return reads it.
    pub link: Slot,
    /// The values that are in registers at the entry.
    pub params: Vec<Value>,
}

/// Where the variables lie, and what is claimed about them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The first byte of each slot.
    pub offsets: Vec<u32>,
    /// For each step that is a waiting call, in order: how many bytes of the
    /// frame the callee leaves alone. Its own frame starts at or after that.
    pub extents: Vec<u32>,
    /// One claim for each block, in order (see [`block_starts`]).
    pub claims: Vec<Claim>,
}

/// What holds where a block starts. The sets are sorted.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Claim {
    /// No other value is still used.
    pub values: Vec<Value>,
    /// The contents of no other slot are still used.
    pub slots: Vec<Slot>,
    /// No other slot is lent.
    pub lent: Vec<Slot>,
}

/// The first step of each block: the entry, each target of a jump, and each
/// step after a jump or a return.
pub fn block_starts(steps: &[Step]) -> Vec<u32> {
    let mut first = vec![false; steps.len()];
    if let Some(entry) = first.first_mut() {
        *entry = true;
    }
    for (i, step) in steps.iter().enumerate() {
        if let Step::Jump { targets, .. } = step {
            for &t in targets {
                if let Some(f) = first.get_mut(t as usize) {
                    *f = true;
                }
            }
        }
        if matches!(step, Step::Jump { .. } | Step::Return { .. }) && i + 1 < steps.len() {
            first[i + 1] = true;
        }
    }
    (0..steps.len() as u32)
        .filter(|&i| first[i as usize])
        .collect()
}

/// A set of small numbers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Set(Vec<u64>);

impl Set {
    fn new(len: usize) -> Set {
        Set(vec![0; len.div_ceil(64)])
    }
    fn of(len: usize, members: &[u32]) -> Set {
        let mut s = Set::new(len);
        for &m in members {
            s.insert(m);
        }
        s
    }
    fn insert(&mut self, x: u32) {
        self.0[x as usize / 64] |= 1 << (x % 64);
    }
    fn remove(&mut self, x: u32) {
        self.0[x as usize / 64] &= !(1 << (x % 64));
    }
    fn has(&self, x: u32) -> bool {
        self.0[x as usize / 64] >> (x % 64) & 1 == 1
    }
    /// Add the members of `other`, and say whether any was new.
    fn add(&mut self, other: &Set) -> bool {
        let mut new = false;
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            new |= b & !*a != 0;
            *a |= b;
        }
        new
    }
    fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        self.0.iter().enumerate().flat_map(|(i, &word)| {
            let mut rest = word;
            std::iter::from_fn(move || {
                (rest != 0).then(|| {
                    let bit = rest.trailing_zeros();
                    rest &= rest - 1;
                    i as u32 * 64 + bit
                })
            })
        })
    }
}
