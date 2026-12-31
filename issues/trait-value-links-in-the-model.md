# The model of erasure has no links between trait values' tables

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `core.any.open`

With `trait Grow { type Next: Grow; }`, the compiler gives the table of a trait
value one more word per bound on an associated type: the address of the table
for `Next: Grow` (#923, `assoc_bounds` in erasure's `link.rs`). The Lean model's
table (`Erase.lean`, `.table I`) doesn't have these words, so `cargo xtask
lean-compare erase` reports a difference for every such program. The only one
in `litmus-chapter13` is "constants as lengths, a trait value whose associated
types grow, beside a constant", which is stored as only checked.

The model needs the same words, filled for one level. The word of a table that
was reached only by such a link still holds the table's own address. Nothing
reads it: going two levels from a hidden type is P0300 today, written out as
`<S::Next as Grow>::Next` or by passing `S::Next` to a function that asks for
`Grow`. Whoever lifts that limit has to fill the word first, or the wrong
implementation runs.

## Log

### 2026-12-31
Found by comparing the programs of RFC 0213's build with the model.
