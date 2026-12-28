# Keep current runtime names in failed proof strategies

- **Kind:** task
- **Status:** open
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
