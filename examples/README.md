# Examples

Larger programs written against the specification. None has been run.
Where a proof is long, its shape is given in a comment and the term is
left as `..`.

| File | What it shows |
|---|---|
| `binary_search.pvb` | Kept facts that are `forall`s, proved by closures |
| `vec.pvb` | A growable array over memory tokens; dependent fields |
| `stack.pvb` | An owned linked list; moves in and out of `self` |
| `chain.pvb` | Freeing a pointer chain; a kept permission whose type changes |
| `array_vec.pvb` | Inline storage with a union |
| `arena.pvb` | Handles that cannot dangle, from an authoritative-set resource |
| `graph.pvb` | Branded indices: the proof rides in the element type |
