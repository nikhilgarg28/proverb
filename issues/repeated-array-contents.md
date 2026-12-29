# Carry the element of a repeated array through a slice loan

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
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

### 2026-12-28, PR #973

`std::logical::replicate` names the same checked list operation as the
array snapshot. The library proves `repeated_at(n, x, i)(bound)` once
by induction. Given a bound against the list length, the result says
that the element snapshot at `i` equals `x`. Project that equality with
`congr` to obtain the byte value. The original bare `prove!` still needs
that explicit step. No rule expands the array or searches for this lemma.

The driver test
`repeated_elements_are_available_through_full_and_interior_slice_loans`
checks the full slice for arbitrary bytes and indices, the empty length,
a subrange using `take_index` and `drop_index`, and an unchanged read.
It rejects a bound one past the end, a wrong byte, reuse after a write
and a read of an empty repeat. The same cache checks the original again.

### 2026-12-29, PR #973

A captured list can hide the repeat from the existing length shortcut.
Reflexivity could prove `length(xs) === N` by counting all N elements.
Use the checked `List.length_replicate` proof first for either order
of that equation. For an index bound, transport the exact fact at N
when present. The shortcut checks its proof against the original goal.
It never asks search to solve a second goal.

`a_captured_repeat_uses_the_length_lemma_before_computation` inspects
the proof of both equations and the bound. Bypassing the shortcut
failed that test even though the equation remained provable. The test
also removes the bound and changes the count. Passing a bound at N
directly to `repeated_at` can still make conversion count the list.
State the length once and use the same bound at `length(xs)` for the
read and the lemma to avoid that cost.
