# Slice operations

`std::slice` gives slices the operations Rust gives them, as methods on
`[T]` with Rust's names and argument order. This chapter states what holds
for all of them and where they differ from Rust. The contracts are the
signatures in [std](../std/slice/api.prvb) itself, which every caller
checks against. They are not repeated here.

The methods follow the existing rules for the [slice type](02-types.md),
[accessors](04-functions.md) and [proved operations](06-operations.md).
Indexing and ranges, `s[i]` and `s[lo..hi]`, are in
[indexing contracts](index.md). Iterators over a slice are in
[array traversal](array.md).

A slice contains initialized elements. Positions in a contract are
relative to the slice the method is called on, so position zero of a
subslice is its own first element. A container that exposes its
initialized prefix as a slice gets the same methods, and its spare storage
lies outside them. No method allocates, calls the operating system or can
abort.

## A proof in place of a check

Where Rust panics, or returns `None` because an argument does not fit, the
method takes a proof that it does fit and returns the value itself.

```
if !s.is_empty() {
    let x = s.first();
    ..
}
```

A caller gets the proof from a branch, as here, or from a fact it already
has. This is why there is no `split_at_checked` and no `get`: branch on
`mid <= s.len()` and call `split_at`, or on `i < s.len()` and use `s[i]`.
A method whose Rust version always succeeds, such as `trim_prefix`, takes
no proof.

`binary_search` and its variants return a `Result`, as in Rust, because
both answers carry a position.

## What a contract promises

**Snapshots and models.** A type's `Model` may leave out part of its value.
A method that lends, moves or copies elements therefore promises that their
snapshots are equal, not only their models. A proof hole derives the equal
models from that (`logic.hole.fact`).

**Loans.** The facts about a lent element or subslice hold at once. The
facts about the parent's final value hold when the loans end, and say what
every element is then, including those the caller did not touch. After a
split, the parent holds the final contents of each part at that part's
original positions. The length never changes.

**Whole result.** A method that writes says what every position holds
afterwards. `reverse`, `rotate_left`, `rotate_right`, `copy_within` and
`swap_with_slice` relate each position to a position in the entry value.

In a contract, `s.update(i, x)` is `s` with one element replaced, and
`s.splice(lo, hi, part)` is `s` with a range overwritten. Both keep the
length, and neither runs or copies anything.

Moving an element never requires `Copy`. `swap`, `reverse`, the rotations,
`swap_with_slice`, sorting and selection work for every element type that
can be ordered or moved. `fill`, `copy_from_slice` and `copy_within` copy.
`clone_from_slice` calls `clone`, and `fill_with` calls a producer once for
each position, in order.

## Ordering and search

`binary_search` requires a proof that the slice is sorted: every earlier
element is at most every later one, in the order of `TotalOrder`.
`check_sorted` decides exactly this in one pass, and its true branch gives
the proof. The proof can be used for any number of searches while the slice
is unchanged. `check_sorted` is the one method Rust does not have.

On `Ok(i)` the element at `i` equals the key. If several do, `i` is the
last of them. Rust allows any. On `Err(i)`, `i` is where the key can be
inserted: every element before it is smaller and every element from it on
is greater.

`binary_search_by`, `binary_search_by_key`, `partition_point`,
`is_sorted_by` and `is_sorted_by_key` take a callback, and a callback need
not describe an ordering. Their contracts promise only bounds. With a
consistent callback they return what Rust returns.

## Sorting

`sort` promises that the result is ordered, is a permutation of the input
and keeps equal elements in their input order. `sort_unstable` promises the
first two. The `_by` and `_by_key` forms promise the length and the
permutation, whatever the callback answers.

`permutation(a, b)` is stated on lists of snapshots. It means that every
property of `a` that survives exchanging any two valid positions also holds
of `b`. A client uses it through that elimination, without opening the
definition.

The stable forms take quadratic time at worst, because they use no extra
storage. The unstable forms take O(n log n).

## Selection

`select_nth_unstable(i)` lends the part before position `i`, the element at
`i` and the part after it. Together they are a permutation of the input.
Every element of the first part is at most the middle one, and every
element of the last part is at least that. Equal elements may be on either
side, and the order inside a part is not specified. The `_by` and `_by_key`
forms promise the sizes, the permutation and what the parent holds when the
loans end.

## Not provided

These safe methods of Rust 1.100.1 have no equivalent yet.

| Rust | Use instead | What it needs |
| --- | --- | --- |
| `get`, `get_mut`, `split_at_checked`, `split_at_mut_checked` | Branch on the bound and index or split | – |
| `first_chunk`, `last_chunk`, `split_first_chunk`, `split_last_chunk` and their `_mut` forms | `s[..n]`, `split_at` | Array loans of a slice (RFC 0103) |
| `as_array`, `as_mut_array` | – | RFC 0103 |
| `as_chunks`, `as_rchunks`, their `_mut` forms and `array_windows` | `chunks_exact`, `windows` | RFC 0103 and iterators over arrays |
| `get_disjoint_mut` | `split_at_mut` | A contract for any number of separate loans |
| `strip_circumfix` | `strip_prefix`, then `strip_suffix` | – |
| `element_offset`, `subslice_range` | – | Comparing the provenance of places |
| `as_flattened`, `as_flattened_mut` | – | A layout fact for an array of arrays |
| `sort_by_cached_key`, `to_vec`, `repeat`, `concat`, `join` | – | A container that allocates |

Methods of one element type, such as those on `[u8]`, and unsafe methods
are outside this list.

## Tests

The [tests of std::slice](../std/slice/tests.prvb) run the operations on
subranges of a small array, including empty ones and both ends, and compare
each result with one worked out by index. After a write they compare the
whole backing array. `proverb test --std` runs them.

The compiler's own tests also check programs that use nothing but the
contracts, and calls that the contracts must refuse. The
[README of std](../std/README.md#unit-tests) says where each kind of test
belongs.
