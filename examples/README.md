# Examples

Larger programs written against the specification. None has been run.
Where a proof is long, its shape is given in a comment and the term is
left as `..`.

| File | What it shows |
|---|---|
| `binary_search.prv` | Kept facts that are `forall`s, proved by closures |
| `vec.prv` | A growable array over memory tokens; dependent fields |
| `stack.prv` | An owned linked list; moves in and out of `self` |
| `chain.prv` | Freeing a pointer chain; a kept permission whose type changes |
| `array_vec.prv` | Inline storage with a union |
| `arena.prv` | Handles that cannot dangle, from an authoritative-set resource |
| `graph.prv` | Branded indices: the proof rides in the element type |
