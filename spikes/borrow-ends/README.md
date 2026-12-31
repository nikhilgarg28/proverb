# Where borrows end (spike S2)

**Question.** Can the compiler find where each borrow ends, one function at a
time, quickly and with clear errors, so that code that stores references needs
no `using` blocks?

**Answer.** Yes, with one small new rule in the core for joins. Two patterns
that Rust accepts need more than this pass.

## What was tried

`let r = x.lend();` stands for a `using` block over the rest of the block.
`desugar.py` rewrites it so; a parser change would replace that. A new pass
over the typed tree (`borrows.rs`) then ends each borrow right after its last
use, instead of at the end of the block.

- A borrow's key is in the type of every value that holds the borrow. So a
  borrow is needed exactly where such a value is still used, and the pass
  infers no lifetimes. It is one walk backward over the body, with no fixpoint.
- On an `if` or `match`, each branch ends the borrow after its own last use, or
  at its start if it has none.
- A borrow from outside a loop that the loop uses ends after the loop.
- A local whose type has a drop that may use the borrow keeps it to the end of
  the local's block. Containers of std's are the exception, as in Rust.
- What a proof mentions counts as used there.

The core checks the result, so a mistake in the pass can refuse a good program
but not accept a bad one.

**The core rule.** Today a join point must have the same holds in force as
its statement. A borrow that ends inside the branches of an `if` needs this:
a hold that every path to the join released is not in force after it. Loops are
unchanged. The Lean model has not been changed and needs the same rule.

## Results

- `run.py`: 41 cases, 39 as rustc 1.101 decides them (`rust/`, `rust.sh`). The
  parser, map lookup, shared list walk and exclusive list walk run without
  `using`. Programs that write, move or lend again while a borrow is in use are
  refused, as is a reference that leaves its scope.
- `join_rule.py`: five broken core programs, all refused. The first is stopped
  by a missing fact before it reaches the new rule; the second reaches it.
- `compare.py`: of the repository's 115 litmus programs that say `using`,
  every accepted one is still accepted with the pass on. One refused program
  is refused with another code (P0224, not P0316).
- The elaborator's tests pass with the pass off and on, and the core checker's
  tests pass with the new rule.
- `timing.py 600` (1,800 functions, median of 7, one thread, Apple silicon):

| | pass, a function | whole check, off | on |
|---|---|---|---|
| no stored references | 0.08 us | 141 ms | 137 ms |
| stored references | 1.5 us | 401 ms | 402 ms |

  One function with 160 borrows takes the pass about 1 ms.

## What Rust accepts and this does not

- `gap_share_lifetime`: two separate borrows passed where one lifetime is
  asked for, as in `longest(&a, &b)`. The core accepts one period that begins
  before both borrows, tried by hand on a core program. The compiler must
  choose which borrows share one. `using (a.lend(), b.lend())` works today.
- `gap_stored_outside`: a borrow made in an inner block and kept in a variable
  from outside it. The same earlier period would allow it for a plain block. A
  borrow begun on one branch or in a loop also needs its hold to start earlier
  or another core rule.

Not tried: giving a longer borrow where a shorter one is expected inside
another type, and a real parser change.

## How to run it

The compiler change is `compiler.patch`, on main `3dcad7f6ee`. The pass runs
only with `PVX_ENDS=1` set. `PVX_REPEAT=N` runs it N more times, to time it.

    python3 run.py PROVERB
    python3 join_rule.py PROVERB
    python3 compare.py PROVERB
    python3 timing.py PROVERB 600
    sh rust.sh RUSTC
