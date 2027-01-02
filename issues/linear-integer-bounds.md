# Which facts does linear get from an unsigned integer?

- **Kind:** decision
- **Status:** open
- **Blocks:** A complete account of which facts linear may use
- **Rules:** `logic.hole.linear.facts`, `types.logical.snapshot.int`

## Question

Does the procedure get the upper bound carried by the snapshot of
each reached unsigned integer?

```rust
fn f(n: u8) { prove!(n <= 255) by linear; }
fn g(n: u8) { prove!(n <= 254) by linear; }
```

The compiler proves the first assertion. Its checked Core applies
`Lin.holds` to the number projected from the snapshot and the proof
projected by `PSigma.snd`. It reports P0312 for the second assertion.
The value 255 witnesses the failure.

`types.logical.snapshot.int` explains the range proof in the snapshot.
`logic.hole.linear.facts` gives a natural atom the lower bound zero but
does not say that the procedure reads its snapshot's upper bound.
The Lean comparison currently includes the bound for `u8` and `u32`.

A related question concerns the starting set of facts for `False`.
It names no atom, so the written reachability rule starts with none.
The compiler can use `2 * x === 2 * y + 1` to prove `False` by division.
The comparison follows the compiler and starts with all comparisons
when the goal has no atoms.

For subtraction see the existing finding under milestone 3 in
[Spare values](spare-values-build.md). The evidence comparison leaves
subtraction outside its fragment.

## Options

1. Include the upper bound of each reached unsigned snapshot and start
   atom-free goals with all comparisons. This preserves both examples
   that the compiler proves today.
2. Follow reachability literally. Require a written upper bound, and
   require an explicit proof of a contradiction for an atom-free goal.
   This loses the two successful proofs above.
3. Decide these independently. For example, include snapshot bounds
   but restrict the broader starting set to `False`.

Each option keeps [the 64-fact and atom limits](../design/decisions/linear-considers-64-facts-and-atoms.md)
and [counts only facts that can help](../design/decisions/linear-counts-facts-that-can-help.md).
[Snapshot equality](../design/decisions/rfc-0225-accepted.md) concerns
the fact step and does not decide which comparisons linear may read.

## Log

### 2027-01-02, milestone 7C

The comparison checks both bounds and the parity example in
[the linear fixtures](../lean/Reference/finish/linear).
