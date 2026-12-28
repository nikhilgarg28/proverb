# Compare fixed arrays in test assertions

- **Kind:** task
- **Status:** open
- **Blocks:** direct comparisons in the B+ tree vector oracle
- **Rules:** `types.array`, `values.modes.operators`

## Reproducer

Checking this comparison produces P0300 for an operator on a
nonprimitive type. The example currently uses an element loop.

```proverb
fn same(a: [u32; 2]) -> bool { a == [1u32, 2] }
```

## Done when

Support equality and inequality through the comparison traits for
comparable elements. Check equal arrays, one differing element, empty
arrays and use after comparison. Reject incompatible element types and
lengths. Do not implement equality as a byte comparison.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.
