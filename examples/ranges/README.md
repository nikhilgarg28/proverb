# Three clients of the same range proof

The [local module](range_eq.prvb) uses the free calls from the
[draft build](https://github.com/nikhilgarg28/proverb/pull/971)
of [RFC 0181](https://github.com/nikhilgarg28/proverb/pull/962).
It checks on `6537054ed` without new syntax, axioms or std changes.
Each patch is an experiment against the corresponding example.

`RangeEq(a, u, b, w, n)` says the two intervals fit and their elements
are exactly equal at every relative index below `n`. The clients use
`List<Snap<T>>`. Converting to a user model at the very end lets a caller
recover all the fields even if the model forgets one.

| Call | What it needs | What survives |
|---|---|---|
| `compose(ab, bc)` | Same middle list, offset and count | Equality from the first list to the third |
| `join(left, right)` | Same lists, adjacent intervals on **both** sides | Equality over the sum of the counts |
| `at(same, inside)` | Relative index below the count, both absolute reads in bounds | One pair of equal elements |

All three calls infer the list and offset arguments from typed premises.
The library still has to establish the physical bounds where the
`read_at` terms occur. `at` makes those obligations visible in `needs`.

| Client | What became simpler | What stayed local | Tests passed |
|---|---|---|---:|
| [B+ tree](bplus.patch) | Reassemble the suffix, then join it to the prefix | Size transport and a read at the current index | 5 |
| [LZ4](lz4.patch) | Chain the history through each write | Overlapping matches need a recurrence on the current output | 10 |
| [Allocator](allocators.patch) | Carry any disjoint interval through two operations | Showing disjointness and the value painted inside | 6 |

## Taking the lemmas from std

On [#971](https://github.com/nikhilgarg28/proverb/pull/971) at
`c26d92154`, I applied the same patches in a second copy. I omitted
the local file and the three `mod range_eq;` declarations, including
the two public declarations. I changed every path to that module,
including the tree's independent client, to `std::logical::range_eq`.
The library clients use the same call arguments. One example is
`let both: @(RangeEq(old, j, last, j, 1)) = compose(first, second);`.

| Package | Reused on an unchanged library check | Passing tests |
|---|---:|---:|
| Tree | 21/21 | 4 |
| Allocator | 23/23 | 6 |
| LZ4 | 11/11 | 10 |

I used a fresh `check --lib --threads 1 --deny-warnings` and repeated
it with `--verify-incremental`. The tests used
`test --json --verify-incremental -j 1`. These are typed-body counts.
Each result was compared with a fresh check. I also rebuilt both copies
using the entry points [below](#erasure-and-cost). Each pair of C files
was byte-identical. The tree emitted 82,929 bytes, the allocator 90,220
and LZ4 68,929. This comparison isolates moving the lemmas into std.

The draft also proves that `to_sublist(same)` gives equality of
contents. With `same: @(RangeEq(a, u, b, w, n))` the result is
`@(a.sublist(u, u + n) === b.sublist(w, w + n))`. The result type of
a selection is an ordinary list. The [nested client](https://github.com/nikhilgarg28/proverb/blob/4e0dabfab/compiler/crates/driver/tests/slice_proof_calls.prvb)
uses congruence to take the same inner interval on both sides. Giving
the right selection a different offset failed.

In the reverse direction, `from_sublist(eq, left_fits, right_fits)`
needs both bounds. Two empty lists selected from zero to two both
produce an empty list. The equality holds but no element can be read.
Allowing one extra position on the right failed in the driver test.
For a split and merge I would return `RangeEq` and let the caller
decide when to drop those bounds.

### Reading the resulting equality

At [37ac99dbc](https://github.com/nikhilgarg28/proverb/blob/37ac99dbc/std/range_eq.prvb)
the std version of `at(same, inside)` returns
`@(a[u + j] === b[w + j])`. It uses `read_is_get` internally.
The patches here reproduce the earlier experiment with explicit
`read_at` results at the revision above. Changing just the import
on the tree’s older client would leave a mismatch in the equality
it asks for. The [new client](https://github.com/nikhilgarg28/proverb/blob/37ac99dbc/compiler/crates/driver/tests/slice_proof_calls.prvb)
uses brackets on both sides.

I repeated the three client checks on a local combination of revisions from #971,
#973, #974, #985, #991 and #993. All 14 cases in the [RFC suite](https://github.com/nikhilgarg28/proverb/tree/codex/slice-proof-rfc/litmus/slice-proof)
gave their expected results, including seven rejections. Both driver
tests passed. All 20 client tests passed again with incremental
verification, and the three unchanged libraries reused 55 of 55
typed bodies.

The costs showed up at the boundary between spellings. Existing
contracts for `kept` and `written` use `read_at`. At each old caller
expecting an explicit read I needed two conversions. In the allocator
`cell` is the import alias of `at`.

```proverb
let matched = cell(both, inside);
let l = foundation::logical::read_is_get(old, j + 0, _, _);
let r = foundation::logical::read_is_get(last, j + 0, _, _);
let eq = congr(trans(l, trans(matched, sym(r))), |x: Snap<u8>| u8::model(x));
```

In LZ4, naming that composed equality with its `read_at` type also
helped the last proof step. Dropping these translations leaves P0312.
For a caller using brackets throughout, `cell(both, inside)` is already
the equality it wants. I would align the library's read operations
before adding more lemmas to hide conversions.

## Reproduce

In a clean copy at the repository root with `proverb` on PATH, run

```sh
set -e
git apply examples/ranges/*.patch
for name in bplus lz4 allocators
do
    cp examples/ranges/range_eq.prvb "examples/$name/src/"
    (
        cd "examples/$name"
        proverb check --lib --deny-warnings --threads 1 --verify-incremental
        proverb test --json --verify-incremental -j 1
    )
done
python3 examples/check_scenarios.py
```

The scenario comparison still matched outside the six proof blocks in
these three packages. The following edits each failed a library check.
Try one at a time, repair it and repeat the check using the same cache.

| File under `examples/` | Break the operation | Break the proof |
|---|---|---|
| `bplus/src/impl.prvb` | Read `src[a]` instead of `src[a + i]` | Pass `kept` instead of `joined` to `compose` |
| `lz4/src/lib.prvb` | Write zero instead of `byte` to `output[at]` | Use `compose<Snap<u8>, after, 0, old, 0, orig, 0, start>(step, step)` |
| `allocators/src/impl.prvb` | Write `head` instead of `tail` to `tags[i]` | Use `compose<Snap<u8>, old, j, mid, j, last, j, 1>(first, first)` |

Spelling out the expected middle version prevents a failure to infer
arguments from masking the proof check. The diaries cover [the tree](../bplus/DIARY.md#reassembling-a-page-with-three-lemmas),
[history](../lz4/DIARY.md#preserving-history-with-rangeeq) and
[disjoint intervals](../allocators/DIARY.md#preserving-disjoint-intervals).

## Erasure and cost

Compare `proverb build --bin "$name" --emit c --threads 1 -o out.c` on
copies before and after the change. For the tree only, use the following
`src/main.prvb` in both so the compiled entry actually splits and merges.

```proverb
use bplus::api::{split,merge};
pub extern fn page(x: u32) -> u32 {
    let mut leaf = [1u32, 2u32, x, 4u32];
    let mut sibling = [0u32; 2];
    let pivot = split(&leaf[..], 2, &mut sibling[..]);
    merge(&mut leaf[..], 2, &sibling[..]);
    leaf[3].wrapping_add(pivot)
}
```

The two emitted files were byte-identical in each pair. This checks
erasure on the exercised paths. It says nothing about a different
executable or a change that also moves a runtime helper.

I alternated the original and patched packages for six pairs after
one warmup. Each pair started from new directories. I measured child
CPU time for one-worker release `check --lib --deny-warnings` with
`--timings-json`, then repeated without changes. All fresh checks reused
zero typed bodies. All repeats recomputed zero. Times include checking
the local module in each patched package.

| Client | C bytes | Fresh paired median change, ms (range) | Unchanged paired median change, ms (range) |
|---|---:|---:|---:|
| Tree | 82,929 | +24 (−339 to +249) | +92 (−620 to +235) |
| LZ4 | 68,929 | −36 (−372 to +581) | −105 (−744 to +370) |
| Allocator | 90,220 | +246 (−307 to +668) | −65 (−542 to +582) |

Other builds were running and every range crossed zero. The allocator
deserves another look in isolation. These measurements compare different
client proofs on the same compiler. The [compiler comparison](../PLAN.md#compile-time-acceptance-criteria)
holds the clients fixed.
