# 04 · B+ tree

This is a bounded, in-memory ordered set of `u32` keys. Its root has room
for 16 children, each with a lower fence and an inline eight-key leaf.
Leaves are adjacent in key order. The scanner descends once and continues
through the root's child array. All keys live in leaves.

Read the two scenarios at the bottom of the [spec](src/spec.prvb) first.
The [implementation](src/impl.prvb) supplies the proofs and the scanner.
The [index](src/index.prvb) handles descent and rebalancing.
[Pages](src/pages.prvb) connects array reads to stored keys.
[Order](src/order.prvb) tracks the qualifying keys as the cursor moves.

- `singleton(key)` constructs an ordered tree containing just that key.
- `new()` starts with one empty leaf. `contains` tests membership and
  `leaves` reports the number of active pages.
- `insert` returns `Some(true)` on insertion and `Some(false)` on a
  duplicate. A full target page splits in two before insertion. If the
  root has no room for that split, insertion returns `None` without an edit.
  Sequential insertion of distinct increasing keys first hits this limit
  on the 69th key. Other leaves may still have room.
- `remove` returns whether the key was present. When a non-root leaf drops
  below four keys, it merges with a neighbor or redistributes their keys
  over two pages. The parent adopts the new lower fences.
- `scan(tree, low, high, out)` returns the number of keys written. It stops
  at the exclusive upper bound or when the output slice fills.

## Checked guarantees

`split` copies the suffix into a sibling and identifies its first key.
`merge` preserves the used prefix and appends the sibling. The public
`reassembled` theorem restores the key at **every rank** after this pair
of operations, for arbitrary slice lengths, contents and valid cuts.
The original leaf retains inactive bytes after a split. The proof relies
only on its active prefix.

Every scan result lies in the requested half-open interval and occurs in
a used slot of an active leaf. Two scans meeting at a pivot cannot
return a key in common.

Given [`Ordered`](src/spec.prvb#L73), a caller also gets the exact
strictly increasing prefix. Each eligible key occurs in the output or
the buffer is full of smaller keys. The [one-slot client](tests/index.prvb#L190)
uses this to prove that any eligible key forces success with the
minimum. For an arbitrary key below `high`, [`find_only`](tests/index.prvb#L254)
builds a singleton and proves an exact `Some(key)` answer.

There is no ordering obligation at the call site. The proof of ordering
is needed to use the stronger result. Maintaining that ordering and the
set of keys through arbitrary insertions and removals is still covered
by [tests](tests/index.prvb). See the [diary](DIARY.md#the-first-eligible-keys).

## Checks

After [building the driver](../PROGRAMS.md#run-a-benchmark), run from the repository root.

```sh
compiler/target/release/proverb test --manifest-path examples/bplus/Proverb.toml
python3 examples/bench.py bplus --samples 5
```

The independent client proves pointwise recovery at an arbitrary rank.
The runtime oracle keeps a sorted vector of distinct keys. After each of
1,200 insert or remove attempts it compares a full scan and a bounded scan,
including the first untouched output cell. Other tests force redistribution,
merging, duplicate insertion at capacity, root reuse and every cut of an
eight-key page.

## Work per call

[bench](src/main.prvb) constructs the tree, inserts 60 keys in the order
`(seed + 17*i) % 61`, removes the 30 keys at even insertion positions
and scans `[5, 56)`. To reproduce the [answers](bench.json), sort the
keys at odd positions within the interval, start with their count and fold
with `sum = 31*sum + key` modulo 2³². Initialization is timed.
