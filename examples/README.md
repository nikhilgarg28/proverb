# Examples

Larger programs written against the specification. None has been run.
Where a proof is long, its shape is given in a comment and the term is
left as `..`.

| File | What it shows |
|---|---|
| `binary_search.mn` | Kept facts that are `forall`s, proved by closures |
| `vec.mn` | A growable array over memory tokens; dependent fields |
| `stack.mn` | An owned linked list; moves in and out of `self` |
| `chain.mn` | Freeing a pointer chain; a kept permission whose type changes |
| `array_vec.mn` | Inline storage with a union |
| `arena.mn` | Handles that cannot dangle, from an authoritative-set resource |
| `graph.mn` | Branded indices: the proof rides in the element type |
