# 04 · B+ tree diary

## Two different meanings of "the keys survived"

I started with the [page scenario](src/spec.prvb#L134). Split a full page
at any interior position, then put the two parts back together. A caller
should be able to choose any rank and recover the original key there.
This even makes sense for a page full of duplicate keys, so I didn't ask
the proof to assume sortedness or uniqueness.

The shortest useful model I found was `Run`. It says two slices contain
the same sequence at specified offsets. The [split](src/impl.prvb#L116)
leaves the prefix in place. The merge needs two promises. It preserves
that prefix and copies the right sibling after it. With only the copy
promise, a merge that overwrote the first key could still pass.

The [public theorem](src/impl.prvb#L172) handles the two sides of the cut.
For a rank in the right half, subtract the cut, follow the two copies
and translate back to the original rank. I liked being able to hand that
proof to [a separate caller](tests/index.prvb#L1-L39). It gets the actual
key equality without opening a loop or trusting the index's search code.

That last distinction matters. The theorem covers the page operations
used during rebalancing. It doesn't say the root chose the right two pages.
For that I'd want a tree model relating each separator to all the keys in
its subtree, plus a guarantee about the ordered set after each edit.

I used the suffix case to design the proposed
[slice lemmas](https://github.com/nikhilgarg28/proverb/pull/962).
The two copy guarantees share an intermediate page and offset.
With `restored = compose(moved, joined)`, the caller can recover one
suffix key with `at(restored, inside)`. To recover the whole page,
`join(kept, restored)` needs the separate prefix guarantee. The
[proof methods proposal](https://github.com/nikhilgarg28/proverb/pull/970)
would let this read `kept.join(moved.compose(joined))`. The checked
example here uses the existing list primitives.

## How much can two scans tell us?

I wanted a property of the public tree itself. [Partition](src/spec.prvb#L149)
scans `[0, pivot)` and `[pivot, high)` into unrelated buffers. Every key
in the first result is strictly smaller than every key in the second,
even if a buffer fills halfway through a leaf.

Writing the scenario took two calls and one quantified comparison.
Proving the scanner contract took more work. After each write I had to
keep the interval proof for every earlier element. [extend](src/impl.prvb#L201)
handles the logical update and `push` connects it to the physical one.
In the first attempt P0200 pointed at the outer closure. I got a useful
error location by extracting a logic function with explicit index bounds.
Even forwarding `prior(j, p, q)` directly in `push` failed. Binding its
result and using `g.search(names!())` worked. I'd like to see the goal
and the inferred proposition side by side at the inner expression.

I repeated that change with the [diagnostic test](https://github.com/nikhilgarg28/proverb/pull/973/commits/96fa42c2a2d49c8ac52656a46a7ce8353a0322d3) in #973.
P0200 moved from `let prev` at 252:9 to `prior(j, p, q)` at 259:13.
It now shows the two quantified propositions. The first refers to the
runtime slice, the second to a saved list and its read proof. Both text
and JSON followed the call to 260:13 when I added a line. For a closure
with several statements, locating the first bad one is still open.

### Changes in scratch copies

| Change | Outcome |
|---|---|
| Copy the first source key on every iteration | P0200 at the copied-prefix invariant |
| Accept a key equal to the exclusive upper bound | P0312 in the scanner |
| Omit a key equal to the inclusive lower bound | Verified. The redistribution test and the vector oracle both failed |
| Rewrite `low <= key` as `key >= low` | Verified and all four tests passed |
| Remove either scenario's proof block | P0312 at that goal |

**Returning a subset preserves the partition law.** An empty scan could
satisfy it too. The page theorem has a stronger conclusion because it fixes
the number of keys as well as their values. For the whole tree I would
next specify the returned prefix of a filtered, ordered sequence.

## Editing and tests

The branch where I updated the lower end of the binary search and the
branch where I updated the upper end needed separate assignments to
`bounds`. Moving the identical `bounds = _;` immediately after the join
gave P0312. Pulling the sibling choice into `pair_start` with a result
bound was an effective way to carry a fact out of another branch.

A Rust habit that didn't transfer was comparing a whole array in a test.
On `6537054ed` this reduced example gives P0300 at the comparison.

```proverb
fn same(a: [u32; 2]) -> bool { a == [1u32, 2] }
```

I switched to an element loop. Writing the sorted-vector oracle was
otherwise straightforward. It compares both complete and clipped ranges
after each of 1,200 operations. The small hand-built cases were worth
keeping. They make it clear which update causes a split, redistribution,
merge or capacity failure.

## Comparing a complete scan buffer

On [#973](https://github.com/nikhilgarg28/proverb/pull/973) at `ec9eb3097`,
I replaced the loop in `split_borrow_then_merge` with a single comparison.
The second scan writes only four keys. Checking the last two slots caught
a mistake that the old first-and-fourth checks would have missed.

```proverb
assert(part == [5u32, 6, 7, 8, 7, 8]);
```

All four tests passed with `--verify-incremental`. Changing the final
`8` to `99` failed the named test. The runner still said `explicit abort`.
To reproduce in a copy of this directory with the PR's compiler, apply
[the patch](comparison.patch) with `git apply comparison.patch` and run
`proverb test --verify-incremental`.

The useful guarantee for callers is that the Boolean agrees with equality
of the models. The library proves this for arbitrary lengths by carrying
agreement on the prefix through a loop. At a mismatch, equal lists would
give equal elements at that very index, a contradiction. The two
directions of `list_equiv_reads` also let a caller move between whole-list
equality and individual reads, given equal lengths. The driver tests
exercise a custom element model that ignores a serial number. Two arrays
can compare equal while retaining distinct serials after the call.

I also checked that asking for the contract does not expand the array.
I substituted 0, 2, 64, 32,768 and 262,144 for `N` in this one-file test
and ran `proverb check --threads 1 --deny-warnings` five times per case.

```proverb
fn same(a: &[u32; N], b: &[u32; N]) -> (r: bool)
    gives(@(r <==> a == b))
{
    a == b
}
```

Every length checked. Changing only the body to `a != b` gave P0312 at
every length. From 2 to 262,144, median process CPU time went from 126 to
124 ms for success and 118 to 116 ms for failure. The 64-element positive
case was noisier at 179 ms. This measures the client's proof. Comparing
two equal arrays at runtime still visits every element.

## Carrying a bound through a branch

I retested [the descent](src/index.prvb#L19) on
[#973 at `e0a30a909`](https://github.com/nikhilgarg28/proverb/commit/e0a30a909ab92c259d608a514c598b2a76b80bd7).
After the lower arm writes `lo = mid`, the useful comparison is
`mid < hi`. After the upper arm writes `hi = mid`, it is `lo < mid`.
The proof of `lo < hi && hi <= n` therefore uses different facts in
each arm. The join compares the form of incoming facts about the current
values. It does not search both contexts for a common consequence.

Moving the assignment below the choice now gives P0312 at `bounds = _;`
with a second label at the `if`. The help suggests moving that assignment
to the end of each continuing arm. A local proof declared in the arm
goes out of scope. Assigning to the outer `bounds` checks the intended
statement and carries it to the next iteration.

I also tried `lo = hi` in just one arm. That fails at the assignment
inside the broken arm, with no placement hint. Restoring the original
passed `check --lib --verify-incremental`. The driver test
`explain_a_kept_proof_immediately_after_a_branch` checks both locations
again after adding two lines.

## Reassembling a page with three lemmas

I tried the [same range proposition](../ranges/README.md) as the
allocator and LZ4. The [patch](../ranges/bplus.patch) gives a public
client equality of the exact keys. The interesting part of
`reassembled` became three calls.

```proverb
let suffix: @(RangeEq(before, cut, after, cut, length(right))) = compose(moved, joined);
let all: @(RangeEq(before, 0, after, 0, cut + length(right))) = join(kept, suffix);
subst(size, |n: Nat| RangeEq(before, 0, after, 0, n), all)
```

The middle page disappears in the first call. The next one checks
adjacency on both pages. I still had to change the count to the size
the caller asked for. The outside reader can pick any rank with `at`,
then apply `congr` to view its key as a number.

There was a cost further down in the copy loop. I had to keep the
snapshot of the loaded key and state
`read_at(input, a + at, _) === v`. Reading `src[a]` on every iteration
failed at exactly that proof. Passing the preserved prefix instead of
the second copy to `compose` failed too. All four tests passed after
repair. The split and merge entry produced identical C.

## Proving scan membership

I replaced the value being written by `low`. The old proof passed.
The bounds held and adjacent scans still had disjoint outputs. With a
tree of even keys, scanning from 9 could return 9.

My first fix also passed a bad experiment. I put `member(t, x) -> Prop`
in the public signature and defined it privately. Replacing its body
by `true` still verified the program and passed all five tests. The
only signal was two unused parameters. The implementation could now
choose what the property meant.

The [spec](src/spec.prvb#L65) defines `Member` itself. Its witness
names an active child of the root, a used slot in that child and the
key read there. Both reads also need physical bounds. The spec names
`Child`, so I made the type public and left its fields private. The
[client](tests/index.prvb#L190) needs none of those details. It uses
`hits(0, _)` and `bounds(0, _)` to justify returning the single key
in its buffer. A successful result now means the tree stores that key.

The two nested arrays took more work than the loop. A full slice of
an array has the right contents, but its list of snapshots must be
mapped through the element model. I needed to transport both the
length and the particular read across the equality of the two lists.
I could reuse `same_length` and `cell` for both arrays. Supplying
`ModelOf<Child>` once was enough for the checker to infer both list
arguments from the equality. The bound in `cell` depends on the list,
so the proof quantifies over the bound before substituting.

I had to name intermediate values. Using a field of a model call
directly gave P0300. Binding the model to `tree` and using
`tree.root` worked. A named `page_keys` let the read helper talk
about the list without repeatedly expanding the model. Changing
either read to slot zero then gave P0312 at its `from_slice` binding.

The [runner](../check_scenarios.py) checks both sides of the contract.
Writing `low` and claiming it was the stored value fails at the leaf
read. Replacing just the membership guarantee by `true` lets the
library check and breaks the outside caller at `Some(out[0])`. Both
fail with P0312. Skipping the inclusive lower endpoint still verifies
and fails the vector oracle. Even an empty scan satisfies membership.

All five tests passed with incremental verification in both profiles,
including queries on a tree built from twenty even keys. The local
range patch passed all five too. In eight alternating pairs of
single-threaded library checks against `7036d471c`, the median paired
CPU cost rose by 40 ms fresh and 131 ms on an unchanged check.
Individual fresh differences ranged from −269 to +187 ms. Unchanged
checks reused 26/26 typed bodies, up from 21/21. The release benchmark
object and executable were byte-identical.

## The first eligible keys

On `47cdf4609`, changing `low <= key` to `low < key` still passed.
I wanted a guarantee strong enough to prove a minimum using just one
slot. Requiring every eligible key to appear would be wrong. A scan of
20 keys into four slots has to omit 16 of them.

I kept the unconditional interval and membership facts and added one
[conditional guarantee](src/spec.prvb#L120). If the tree is ordered,
the output prefix is strictly increasing. For **each** eligible key
`x`, [`Covered`](src/spec.prvb#L101) gives the caller one of two proofs.

* `Hit(r)` identifies an actual rank below the returned count with value `x`.
* `Full` says the count equals the buffer length and every returned
  key is strictly smaller than `x`.

So an empty buffer can omit everything. With one free slot it is
impossible to omit any eligible key. Strict order rules out duplicates.
Together these properties fix which prefix to return, even when full.

The [ordering hypothesis](src/spec.prvb#L73) relates keys to physical
positions, bounds the active slots and says that earlier leaves hold
smaller keys than the next fence. It says nothing about scans. At each
step of [binary descent](src/index.prvb#L19), I only have to explain
why the pages being skipped cannot qualify. For the inner loop, using
`8 * i + j` instead of comparing pairs of page and slot numbers made
the arithmetic much easier.

The useful [loop invariant](src/order.prvb#L9) quantifies over an
arbitrary eligible slot. Behind the cursor, it has a rank and value
in the result. Ahead of the cursor, it is larger than all previous
results. I can instantiate this fact at the very key about to be
written. That proves the write extends a strictly increasing sequence.
The proof for an arbitrary slot then either carries a previous rank
through `kept`, records the new rank or preserves the strict bound.
Exiting at the upper limit or the last page rules out all remaining
eligible slots. Exiting at capacity turns those slots into `Full`.

### Can someone else use this?

The [one-slot caller](tests/index.prvb#L190) uses only the public
proofs. On an ordered tree, if there is any eligible key, the call
succeeds and its answer is no larger than that key. To see why,
consider a proposed key `x`. A hit must be at rank zero. In the full
case the single output is strictly smaller. If no key was returned,
neither proof is possible.

I also wanted to know whether anyone could supply `Ordered`.
[`singleton`](src/impl.prvb#L477) builds a tree for an arbitrary
`u32` key and proves both ordering and exact membership. The outside
[`find_only`](tests/index.prvb#L254) proves an answer of `Some(key)`
for every `key < high`, with no ordering assumption left for its
caller. It took explicit writes to expose the first array cells and a
separate length fact to prove that index zero was readable.

In this version, arbitrary `insert` and `remove` calls still give no
preservation proof. I changed insertion to refuse every full leaf.
The library still checked and `first_across_pages` failed on the ninth
insertion. This is where the next state invariant is needed.

### Proof arguments across a write

The eight logical arguments of `emit` can be inferred. Keeping the
specific names on either side of the write makes the difference.

```proverb
let old = snapshots(snap!(out));
let before: @(Ordered(t) ==> Cursor(t, lo, hi, old, used, i, j)) = walk;
let _ # (wrote, _, more) = push(&tree, &mut out, used, key, low, high);
let appended: @Added(old, snapshots(snap!(out)), used, key) = wrote;
let next = emit(t, before, slot, _, _, appended);
```

Using `walk` and `wrote` directly gave P0200 at the entire function on
both `6537054ed` and [#974](https://github.com/nikhilgarg28/proverb/pull/974)
at `047041ffb`. The [reduction](https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/issues/proof-inference-across-write.md)
separates those failures. In the outside caller I also needed to type
the result of `exact(ok)` before unpacking `Prefix::First`.

### Checking the stronger scan

The [runner](../check_scenarios.py) rejects both inventing a key and
skipping the inclusive endpoint. Weakening membership alone breaks the
`Some` return. Weakening the prefix law alone breaks the proof for the
empty answer. Both libraries still check before the client runs.
In separate edits, stopping after one output, skipping the eighth
slot, reversing the fence comparison and returning zero on one-page
trees all failed with P0312.

All six tests passed with incremental verification in both profiles.
The optional range patch also passed all six. The release benchmark
executable and object file were byte-identical to `d7bcd8be1`. That
benchmark exercises ordinary updates and scans. It does not call the
new constructor.

In eight alternating pairs of single-threaded library checks, the median
paired CPU cost over the membership version rose by 139 ms fresh and
151 ms unchanged. Typed bodies went from 26 to 43, with full reuse on
each unchanged check. I repeated the measurements separately after a
run overlapping a debug compiler's std check showed a much noisier
+1,014 ms fresh and +211 ms unchanged. The extra checking here includes
the new constructor, lemmas and proof obligations. Both programs used
the same compiler.

## Original measurements

Five samples of `python3 examples/bench.py bplus --samples 5 --json` on
the [shared setup](../PROGRAMS.md#measurements-for-04-and-05) gave a median
fresh check of 448 ms (352–728 ms). Development builds took 473 ms,
unchanged rebuilds 507 ms and release builds 802 ms. All five rebuilds
reused all 24 typed bodies. That didn't translate into a reliable wall
time improvement on this host.

The median release [workload](README.md#work-per-call) took 2.22 µs per
call, ranging from 1.35 to 2.60 µs. All four tests passed in both profiles,
incremental verification passed and the C executable ran successfully.

## Repeating the experiment

Run `python3 examples/check_scenarios.py --mutations --package bplus`
from the repository root. On `6537054ed` the original passed and each
omitted proof failed at its goal. The original mutation skipped
the lower endpoint and failed `vector_oracle`. The [current runner](../check_scenarios.py)
requires that mutation to fail verification and checks a separate fault
in insertion against `first_across_pages`.
