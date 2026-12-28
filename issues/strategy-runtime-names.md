# Keep current runtime names in failed proof strategies

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
- **Blocks:** distinguishing two allocations and a decoder output in P0312
- **Rules:** `logic.strategy.run`, `logic.version`

## Reproducer

Check this client. The failed search prints
`_ + x <= _ || _ + y <= _`. A similar read after a mutable call prints
`_[i]` for the output buffer.

```proverb
fn get(n: usize) -> Option<usize> { Some(n) }
fn f(x: usize, y: usize) {
    if let Some(a) = get(x) {
        if let Some(b) = get(y) {
            prove!(a + x <= b || b + y <= a) by search;
        }
    }
}
```

## Done when

Keep the source names of distinct results and current slice reads in
the primary goal and relevant facts. Never expose a generated name or
silently identify an earlier version with a later value. Check text and
JSON, with a positive control where the strategy succeeds.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-28, PR #973

The allocator failure retained both names in text and JSON. The
output buffer test passed too. Names are deduplicated in encounter
order. Keep this issue open for quantified names and facts absent
from the written goal.

### 2026-12-28, PR #973

The driver test `strategy_errors_name_current_values_read_in_the_goal`
checks both output formats, two quantified indices, an explicit
`intro`, a fact mentioning a different result, a write and a repair.
The LZ4 failure now reads `out[i] === input[i]`. An old parameter bound
appears as `n (earlier) < 5` alongside the current `n < 15`.
`a_strategys_error_keeps_the_compilers_names_out` also checks a real loop
index without exposing the hidden iterator.

The display index is built only for a failed strategy. It maps exact
variables to currently readable whole places. The written binder prefix
follows introductions, stopping at a split or rewrite. Inferred quantifiers
get fresh mathematical names. Unidentified intermediate values can still
appear as `_`. No history is reconstructed by walking equality proofs.
