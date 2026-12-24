# Which parent hold authorizes a lending scope?

- **Kind:** decision
- **Status:** open
- **Blocks:** lowering lending to checked scope entry and exit
- **Rules:** `core.check.enter`, `core.check.enter.pinned`, `core.check.hold.exit`

## Question

Does an exclusive lender keep an exclusive parent hold while passing
a shared view to the two scope methods? The Core entry rule requires a
shared hold. A mutable loan needs exclusive access to the original place
for its full duration. A shared argument to a method alone cannot establish
that exclusion.

I recommend recording the parent mode separately from the method argument
mode. Admit the pair of methods from one instantiated Scope implementation.
Keep that witness, the owner place and the fresh key on the live hold. An
exit consumes exactly the pinned permission of that hold. Recover the
original parent access only after exit. The alternative is a separate
exclusive form of entry, with duplicated rules for the same state changes.

A positive example should enter, borrow, exit and release. Negative examples
should swap same-shaped implementations, owners and keys independently,
and try an early return before release. Matching a function by its spelling
would admit unrelated exits.

## Log

### 2026-12-13, PR #225

The Rust implementation currently supplies no matching exit. Keep this
feature unavailable until the checker and the model agree on the evidence.

### 2026-12-22

The owner chose a separate exclusive form of entry, the trait `ScopeMut`
(S8 in [scope-entered-and-held](scope-entered-and-held.md), RFC 0087). The
method argument mode and the parent hold's mode are the same: `&` for
`Scope`, `&mut` for `ScopeMut`. The build is PR #307.
