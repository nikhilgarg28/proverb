# Compiler holds a copied field across a move in a struct literal or call

- **Kind:** task
- **Status:** open
- **Blocks:** compiler agreement for a copied field followed by a move
- **Rules:** `values.exclusive.extent`, `types.struct.literal`, `values.modes.bare`

## Compiler bug

[values.exclusive.extent](../spec/03-values-and-places.md) says “A read of a
`Copy` value ends with its expression”. In `Holder { n: g.n, value: g }`,
the read of `g.n` ends before the move of `g`, whichever field is declared
first. The same holds for `h(g.n, g)` when h takes a u32 and a Guard.
The compiler rejects the call with P0307.

With a non-Copy Guard that implements Drop and has a u32 field n, compare
these initializers for a Holder with fields value and n.

| Written initializer | Compiler, value declared first | Compiler, n declared first |
|---|---|---|
| `Holder { n: g.n, value: g }` | P0310 | accepts |
| `Holder { value: g, n: g.n }` | P0310 | P0310 |

## Required behavior

Save the copied argument or field before an overlapping later move.
Both read-first literals and the read-first call must pass. Keep the
move-first literals and the reverse call (with matching parameter order)
rejected. Verify that disjoint operands retain their existing lowering.
The shared model already evaluates the initializers in written order.

## Log

### 2026-12-30, PR #1091

Reproduced on bbec590629. The four cases are in
`lean/Reference/finish/construction`, under `read_first`, `move_first`
and their `declared_n_` counterparts.

The follow-up review identified the rule above and the call case.
The compiler fix belongs in a separate change.
