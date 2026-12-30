# Reading a field before moving its owner in a struct literal

- **Kind:** decision
- **Status:** open
- **Blocks:** agreement on out-of-order initializers that read and move the same local
- **Rules:** `types.struct.literal`, `values.modes.bare`, `core.check.construct`

## Question

Does each initializer finish in written order, including taking its
operand, before the next initializer starts? Core takes the fields in
declaration order. The source rule requires every field exactly once,
but does not state when the read happens.

With a non-Copy Guard that implements Drop and has a u32 field n, compare
these initializers for a Holder with fields value and n.

| Written initializer | Compiler, value declared first | Compiler, n declared first |
|---|---|---|
| `Holder { n: g.n, value: g }` | P0310 | accepts |
| `Holder { value: g, n: g.n }` | P0310 | P0310 |

## Options

1. Finish each initializer in written order. Save the copied n before
   moving g, then pack in declaration order. Both read-first cases pass
   and both move-first cases fail. This is the behavior under review in
   the shared model.
2. Require the operands to remain available in declaration order as well.
   This preserves the observed compiler results but makes the legality
   of a use depend on the order of the declarations.

## Log

### 2026-12-30, PR #1091

Reproduced on bbec590629. The four cases are in
`lean/Reference/finish/construction`, under `read_first`, `move_first`
and their `declared_n_` counterparts.
