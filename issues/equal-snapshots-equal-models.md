# Does a hole know that equal snapshots have equal models?

- **Kind:** decision
- **Status:** open
- **Blocks:** contracts in `std::slice` and `std::array` (PR #472) that promise only a snapshot
- **Rules:** `logic.hole.fact`

## Question

Should `_` prove `a === b` from the fact `snap!(a) === snap!(b)`, as
[RFC 0110](../design/rfcs/0110-equal-snapshots-give-equal-models.md)
proposes?

## Options

1. Yes, as one more way that `logic.hole.fact` reads a fact. Recommended.
2. No. A contract states both equations, or its user writes
   `rewrite snap!(a) => snap!(b);` before the use.

## Log

### 2026-12-23, raised

The owner asked in the project thread "Build std slices and arrays" why the
compiler does not provide this.
