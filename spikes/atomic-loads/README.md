# What may a proof assume when a load sees an old write?

**Question.** By `mach.atomic.step` of
[RFC 0134](../../design/rfcs/0134-threads-and-shared-memory.md) every atomic
write leaves a stake at its location, the deposit. A load, such as a
`compare_exchange` that fails, may see a write whose deposit somebody has taken
since. How much of that deposit may its proof still use?

**Tried** with Lean 4.36.0, `lean OldRead.lean`, for any Corp and any number of
steps that it allows:

- `old_read`: the part of the deposit that can be copied is valid beside
  whatever stake the reader has later. That also holds after the rest was
  taken, covered by a `store`, or written again.
- `copy_creates_nothing`: a reader that takes this copy gets no right that
  somebody else has.
- `history`: one write leaves a deposit, a second step takes the part that can't
  be copied, and a third writes the first value again. A reader that sees the
  first write gets the copyable part.
- `retire_beside`: a deposit that nobody has stays in the books after a
  `store`, and the block can still be given up.
- The first example after "Why only the copyable part" is the counterexample to
  using all of the deposit. A reader with three tokens, of three that exist, sees
  the write that left one of them, and would prove that there are four.

**Answer.** The copyable part, and nothing else. The proofs use no axioms.

All steps are in one order here. In C++20 each thread may see them in an order
of its own. The model of `mach.atomic.step`, with which the build of atomics
starts, has to cover that, and nothing here is connected to Core.
