# A loop forgets the struct fields it does not write

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-24, choosing that Core lists only the written fields (RFC 0125)
- **Blocks:** the build that keeps them
- **Rules:** `core.check.join`, `core.check.loop`, `elab.join`, `logic.version`

## Question

How should a loop keep what it knows about struct fields it never writes?

1. **Core lists only the written fields** (chosen). A loop or `if` that writes
   `p.x` makes only `p.x` unknown, and `p.y` stays as it was, with no extra
   facts. This changes a rule of Core.
2. Carry a fact for each unwritten field, as an `if` did. Core stays as it
   is, but every such fact slows the proofs after it: with 30 fields, three
   `if`s that write one field took 0.5 s more than with 2 fields.
3. Leave it as it is. The program carries `p.y === 1` through the loop in a
   `let mut` proof that it assigns in each round.

## Log

### 2026-12-24, project thread "Fix gaps in proving index bounds"
Found in a model of a CPU as a struct with one field for each register, where
a loop that wrote one register forgot all the others. The owner chose
option 1 on a decision card.
