# The model of erasure doesn't read the links between trait values' tables

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `core.any.open`

With `trait Grow { type Next: Grow; }`, the compiler gives the table of a trait
value one more word per bound on an associated type: the address of the table
for `Next: Grow` (#923, `assoc_bounds` in erasure's `link.rs`). The Lean model
writes the same words (`linksOf` in `Erase.lean`), but it doesn't read them yet:
a call of a member of `S::Next`, for the hidden type `S`, isn't lowered there.
No program in `litmus-chapter13` has such a call.

The words are filled for one level. The word of a table that was reached only
by such a link still holds the table's own address. Nothing reads it: going two
levels from a hidden type is P0300 today, written out as
`<S::Next as Grow>::Next` or by passing `S::Next` to a function that asks for
`Grow`. Whoever lifts that limit has to fill the word first, or the wrong
implementation runs.

## Log

### 2026-12-31
Found by comparing the programs of RFC 0213's build with the model, which writes
the words since then.
