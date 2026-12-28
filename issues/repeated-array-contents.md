# Carry the element of a repeated array through a slice loan

- **Kind:** task
- **Status:** open
- **Blocks:** using initialized allocator tags without another reset loop
- **Rules:** `types.array`, `logic.index.list`, `logic.hole.fact`

## Reproducer

The last line gets P0312. Giving the initial value of every byte
explicitly in the contract of a reset function works.

```proverb
fn first() {
    let a = [0u8; 8];
    let s = &a[..];
    prove!(forall |j: Nat| j < 8 ==> s[j] === 0);
}
```

## Done when

Supply a checked route from repetition to the pointwise fact for
any in-bounds index, including through a full slice. Check a zero count,
an arbitrary repeated byte and an interior subslice. A changed element must
invalidate the old fact about that element. Prefer a library lemma before
extending default proof search.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.
