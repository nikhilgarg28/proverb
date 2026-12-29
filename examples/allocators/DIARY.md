# 05 · Allocator diary

## Make failure mean something

After JSON, I wanted the spec to rule out an allocator that simply
returns `None`. What would prevent that? A nonempty arena
isn't enough. Eight consecutive free bytes in the middle of a 16-byte
arena can straddle the boundary between two eight-byte buddies.

The [spec](src/spec.prvb) uses two small inductive propositions. `Grid`
names the candidate positions reached by stepping one width at a time.
`Fit` says this candidate is free or a later one fits. The implementation
can return `None` only if it can refute `Fit` and leave the map unchanged.
The [search](src/impl.prvb#L139) mirrors those two cases. A failed probe
supplies a particular occupied byte. Running out of space rules out a
whole remaining class of candidates.

I was especially happy with the [outside caller](tests/arena.prvb#L17).
After an allocation it keeps the position proof. After a release it has
fresh evidence that the span is free. [reusable](src/impl.prvb#L489)
combines them to show that a second search of this width must succeed.
It works even if other blocks already occupy the arena. It needn't get
the same offset back.

## Avoiding a circular test

The [first scenario](src/spec.prvb#L134) takes a proof that the first
request fits. Two successful allocations can't overlap. The same byte
would have to be both zero and a live head or continuation marker. The
middle snapshot is important here. The second allocation's precondition
and the first allocation's result describe exactly that state.

I still wanted a test where the caller owes no facts about a hidden
allocator state. [Reclaim](src/spec.prvb#L159) starts with a local array
and an arbitrary width from 1 to 64. It resets the arena, takes that many
bytes, releases them, and demands **all 64 bytes at offset zero**.
This caught a missing requirement in my first draft. Knowing only that
the released span became free left room for either operation to damage
some other byte.

I added `Outside` to both operations. The [proof](src/impl.prvb#L564)
uses release's guarantee inside the span and chains the two unchanged-byte
proofs everywhere else. That one invariant did more for the user-facing
claim than any extra facts about the search order.

## Which mistakes survived the original contract?

| Change in a scratch copy | Outcome |
|---|---|
| Always return `None` from `take` | P0312 at the return |
| Always return zero from `try_release` | P0312 at the return |
| Write 254 instead of 255 in a block's interior | P0312 when establishing `Live` |
| Try the highest aligned free address first | Verified. Four of six tests failed, including both bitmap comparisons |
| Reverse the operands of the remaining-space comparison and flip the inequality | Verified and all six tests passed |
| Remove each of the three proof blocks individually | P0312 at each goal |

The original contract permitted any fitting block. The bitmap tests
demanded the lowest one. I have since [added that guarantee](#proving-first-fit).

There is also a limit to what a `Live` proof buys. It describes current
metadata. Two clients holding the same old offset don't thereby own two
different allocations. A stale offset reused by a new request can still
name a live block. To distinguish lifetimes I would need a generation
or an ownership token. The current suite exercises allocation policy and
metadata, with no raw pointers or payload borrowing.

## Editing and tests

I expected a repeated array literal to make the following proof immediate.
In a small standalone example the final line gave P0312.

```proverb
fn first() {
    let a = [0u8; 8];
    let s = &a[..];
    prove!(forall |j: Nat| j < 8 ==> s[j] === 0);
}
```

Trying `by search` exposed the remaining goal. The checker knew the
length of `List::replicate(8, 0)`. It still needed the value of an
arbitrary in-bounds element. The initial contents were visible through
the slice loan.

That made the explicit `reset` useful. It supplies a checked construction
of an arena with room for every supported width, even from arbitrary
prior contents. I also ran into P0300 with this proof shape.

```proverb
fn result(r: Option<usize>) needs(@(r === Some(0))) {
    prove!(r === Some(0)) by {
        match r {
            Some(_) => _,
            None => unreachable(_),
        }
    };
}
```

Using an ordinary `let Some(base) = ... else` with a proved impossible
failure arm made the last step of `reclaim` a bare `prove!(base === 0)`.
I added the explicit returned bound `p + width <= tags.len()` to `take`.
It already followed from the span evidence. Stating it directly also
let the benchmark narrow the offset to `u32` without unpacking that proof.

I removed the explicit proof steps from a client of `disjoint`.
With [#964](https://github.com/nikhilgarg28/proverb/pull/964), the failed
search prints `a + x <= b || b + y <= a`. Being able to see which block
each width belongs to makes it much easier to pick the next lemma.

Unlike using a Rust allocator through a pointer, the tests could compare
every tag with an independent byte bitmap. The two deterministic traces
check 1,024 steps per policy. A separate fragmentation case made the
alignment requirement much easier to understand than a long failing trace.

## Starting with a fresh arena

I tried the [same scenario without the reset loop](initial.patch) on
[#973 at `5e9086755`](https://github.com/nikhilgarg28/proverb/commit/5e90867556ac01b498366c34b279fc92e615f7f0).
For an arbitrary legal width the client now proves that the initial
64 bytes are free, takes a block, releases it, then gets the entire arena
back at offset zero. The signature still asks only for the width bounds.
The original example stays runnable on the baseline compiler.

The key change is a checked read lemma for the list behind `[zero; 64]`.
Here `x` is the snapshot of the initializer, `j` is any index in the
arena and `b` proves it is in bounds.

```proverb
let same: @(read_at(initial, j, b) === x) =
    std::logical::repeated_at(64, x, j)(b);
trans(congr(same, |byte: Snap<u8>| u8::model(byte)), val)
```

I still had to say that the snapshot models zero (`val`), connect the
list length to the capacity and project the equality through the byte
model. That costs a dozen lines inside `Free::Clear`. Once I had `Free`,
the existing `prefix_fits` and `restored` lemmas worked unchanged.
The final proof now matches the option directly. Only its `None` arm
needs an explicit impossibility proof.

Changing the initializer to one failed at `u8::model(x) === 0`.
Changing the final claim alone to `Some(1)` failed at that claim.
Both produced P0312. After restoring the original, the incremental check
with warnings denied and all six client tests passed. This exercises
the proof of reclamation. Reapplying the patch to a clean checkout,
I checked that the two functions differed from their templates only
inside five proof blocks. Omitting any one failed at its goal. At that
revision, choosing the highest fitting address still verified. The `buddy_bitmap` test
caught that change, since the contract leaves the choice of placement
open for smaller blocks.

To repeat the experiment, use a clean checkout of this PR and put the
driver from the linked revision on `PATH`.

```sh
git apply examples/allocators/initial.patch
python3 -B examples/check_scenarios.py --package allocators --mutations
cd examples/allocators
proverb check --lib --deny-warnings --verify-incremental
proverb test --json
```

## Cost of spelling the bound

The compact version of the client was surprisingly expensive to check.
I varied only the repeat count within each program. The element value
and index stay symbolic. Here are the two ends of the comparison.
`xs` is `snapshots(snap!(s))` for a full slice of `[v; N]`.
`N` stands for a numeral in the measured programs.

```proverb
forall |j: Nat| j < N ==> s[j] === v
forall |j: Nat| j < length(xs) ==> u8::model(read_at(xs, j, _)) === v
```

The second form can pass the same bound to the read and to
`repeated_at(N, snap!(v), j)`. The first form also needs to relate the
numeral to the slice length and the logical index to the exact read.
These are pointwise claims about the actual initializer. The second
form does not separately assert the length. A caller who needs the
length as well should account for its proof separately.

| Claim | Elements | Correct byte, ms | Wrong byte, ms |
|---|---:|---:|---:|
| Snapshot equality | 64 | 128 | 114 |
| Snapshot equality | 32,768 | 136 | 113 |
| Snapshot equality | 262,144 | 133 | 116 |
| Byte model via `read_at` | 64 | 124 | 117 |
| Byte model via `read_at` | 32,768 | 135 | 121 |
| Byte model via `read_at` | 262,144 | 127 | 128 |
| Direct `s[j]` with literal bound | 64 | 231 | 202 |
| Direct `s[j]` with literal bound | 32,768 | 2,251 | 1,995 |

These are medians of five checks after a warmup, in child CPU milliseconds
with the release driver at `5e9086755`, one thread and one pinned CPU.
They include process startup. Each negative control changes only the claimed
value to another parameter and must fail with P0200. The machine was shared.
In a separate probe, even proving the list length alone got slower on
`6537054ed` as the repeat grew. The measurements isolate a costly spelling.
They do not identify which normalization step causes it.

### Keep the bound at the list length

The fourth case in [the comparison](compare_repeats.py) retains direct
indexing. It makes the relationship to the capacity explicit once.

```proverb
let _len: @(length(xs) === 32768) = _;
let _all: @(forall |j: Nat| j < length(xs) ==> s[j] === v) = |j, b| {
    let same: @(read_at(xs, j, b) === x) = repeated_at(32768, x, j)(b);
    congr(same, |byte: Snap<u8>| u8::model(byte))
};
```

The key is that `b` says exactly what the read and the lemma require.
The [#973 compiler](https://github.com/nikhilgarg28/proverb/pull/973)
first uses the checked `List.length_replicate` theorem for the length
of the captured list. It can also transport an exact bound from the
repeat count to that length. An explicitly passed proof of `j < 32768`
can still make the kernel count the elements to check that the proof
fits. A temporary trace on 512 elements showed four visits to the
same intermediate numeral on that path before the change and two after.
The new case had zero such visits. The
[regression test](https://github.com/nikhilgarg28/proverb/blob/28c5a4e72/compiler/crates/elab/src/from_typed/search.rs#L7247)
inspects the proof term. Bypassing the shortcut failed the test even
though computing the length still proved the equality.

I ran each source on the drivers before (`0369520bb`) and after
(`28c5a4e72`), alternating order on one CPU with separate std caches.
These are median child CPU times in ms across five pairs after a
warmup, including startup. The right column is the median of the
paired changes, with the smallest and largest change in brackets.
The wrong byte must fail with P0200.

| Bound | Count | Claim | Before | After | Paired change |
|---|---:|---|---:|---:|---:|
| `length(xs)` plus length proof | 64 | Correct | 272 | 283 | +4 [−60, +68] |
| Same | 64 | Wrong byte | 240 | 244 | +9 [−101, +23] |
| Same | 32,768 | Correct | 951 | 271 | −669 [−750, −563] |
| Same | 32,768 | Wrong byte | 590 | 181 | −406 [−532, −373] |
| Literal | 64 | Correct | 246 | 201 | −17 [−82, +5] |
| Same | 64 | Wrong byte | 239 | 232 | +12 [−17, +20] |
| Same | 32,768 | Correct | 2,689 | 1,408 | −1,280 [−1,469, −1,158] |
| Same | 32,768 | Wrong byte | 1,846 | 1,014 | −830 [−990, −827] |

The small cases varied both ways. All four large cases improved in
every pair. In a separate five-sample run at 262,144 elements the
new spelling took 266 ms for a correct claim and 228 ms for the wrong
byte. I would use that form for a large fixed buffer. The proof of the
length is still explicit and no longer dominates checking.

Run all four forms on Linux with the linked driver on `PATH`.

```sh
python3 -B examples/allocators/compare_repeats.py --samples 5
```

## Using one list length

I tried changing the 26 `length(m)` calls in the allocator to `m.len()`
on [the projection draft](https://github.com/nikhilgarg28/proverb/pull/993).
The [live block](src/spec.prvb#L13) is the smallest place to see why a
method that returns the right number can still be awkward.

```proverb
0 < width && at + width <= m.len() && u8::model(read_at(m, at, _)) === width
```

There is room for a nonempty block, so its first byte exists. At
`d5a73c6f3`, the hole in `read_at` nevertheless failed with P0312.
The arithmetic gave me `at < len(m)`. The read needed `at < length(m)`.
Those were independently defined counts. I would have had to get
`length_is_len(m)` into scope just to state the public proposition.

The draft now resolves the method and both free names to the same
prelude definition. This statement checked unchanged. The proof that
we can reclaim all 64 bytes after one allocation and release also
checked. All six runtime tests passed. The [compiler test](https://github.com/nikhilgarg28/proverb/blob/codex/build-project/compiler/crates/driver/tests/logical_slice_view.rs)
also tries to read at `xs.len()`. That still fails with P0312.

## Preserving disjoint intervals

I changed [the frame](../ranges/allocators.patch) to promise exact
equality for **any** interval disjoint from the paint. My first attempt
used a prefix and a suffix. Even stating the suffix length as
`length(old) - end` required a proof that the end fit. I could package
the subtraction on its own, but the proof of `Free::Clear` still failed.
Quantifying over the offset and width avoided subtraction.

The proof of `Outside` still had two branches with identical bodies.
Deciding `i + w <= at` supplies different arithmetic facts on each
side. A bare hole did not split the disjunction. In `restored` I took
a one-tag interval on either side of the intermediate state, applied
`compose(first, second)` and then `at` (imported as `cell`) at zero.
Only then did I need the numeric model. For a caller interested in a
single tag I prefer the original pointwise fact. The stronger frame
pays for itself when a caller wants a whole interval.

The [shared experiment](../ranges/README.md) passed all six tests.
Painting the head tag in a tail cell failed. Passing `first` twice
with explicit versions failed too, but on `6537054ed` the compiler
blamed the following proof of `0 < 1`. The bad call had already made
the context unusable at that point.

On [#973](https://github.com/nikhilgarg28/proverb/pull/973) at
`a8c679fca` the same edit produced P0312 on the call to `compose`
at 565:60. Before the fix I got 566:40 on the following underscore.
The compiler now keeps the first failing entry while checking the
context. The [regression test](https://github.com/nikhilgarg28/proverb/blob/a8c679fca/compiler/crates/driver/tests/build_commands.rs#L15383)
checks the span in text and JSON after moving the call and after
removing the hole. With a good call and a false bound, the error
moves to the bound.

### How much does reporting the right call cost?

I reduced the two proofs of disjoint intervals to equalities to isolate
the error path. In the [driver test](https://github.com/nikhilgarg28/proverb/blob/a3231ae9c/compiler/crates/driver/tests/build_commands.rs#L15383)
insert `let h0: @(x === y) = first;`, then `let h1: @(x === y) = h0;`
and so on. Pass the last name twice to `trans`. For the good case pass
`second` as its second argument. Leave the proof of `0 < 1` after it.

The release drivers at `6537054ed` and `a3231ae9c` agreed on every
verdict. The latter reported the bad call at column 28 at every size.
These are medians of process CPU time in ms, one thread pinned to a CPU,
four alternating pairs per row after a warmup. The times include startup.

| Aliases | Valid, main | Valid, #973 | Invalid, main | Invalid, #973 |
|---:|---:|---:|---:|---:|
| 16 | 184 | 181 | 158 | 163 |
| 32 | 183 | 166 | 168 | 170 |
| 64 | 180 | 174 | 196 | 209 |
| 128 | 189 | 173 | 348 | 367 |

At 512 aliases a separate single run took 5,664 and 5,712 ms for
the error. The time was in `chapter13-frontend`. Deleting just the
subsequent hole brought that down to 231 and 161 ms. Keeping the
hole but making each alias name `first` directly took 168 and 163 ms.
The change to the diagnostic alone left this cost in place.

I timed the two parts of filling the hole separately in a temporary
debug build. With 256 aliases, looking for a proof took 7.86 s and
figuring out what advice to give took another 1.93 s. Neither could
produce useful results under a binding the kernel had already rejected.
[#973 at `575473356`](https://github.com/nikhilgarg28/proverb/blob/575473356/compiler/crates/elab/src/from_typed/holes.rs#L858)
checks for such a rejection when a hole is reached under new local
definitions. It skips both steps on that error. The [unit test](https://github.com/nikhilgarg28/proverb/blob/575473356/compiler/crates/elab/src/from_typed/holes.rs#L1051)
failed before the change. It checks recovery too.

I repeated the same experiment with the release drivers before
(`a3231ae9c`) and after (`575473356`). Each cell is the median of four
measurements in CPU ms with one worker. The wrong argument must still
fail at column 28 with P0312.

| Aliases | Valid before | Valid after | Invalid before | Invalid after |
|---:|---:|---:|---:|---:|
| 16 | 174 | 166 | 157 | 155 |
| 32 | 178 | 162 | 167 | 165 |
| 64 | 165 | 185 | 216 | 148 |
| 128 | 221 | 218 | 399 | 181 |
| 256 | 193 | 198 | 1,070 | 178 |
| 512 | 250 | 238 | 5,439 | 191 |

Every invalid case at 64 aliases and above improved in every pair.
The 512-alias savings ranged from 5,198 to 5,319 ms. The valid cases
varied in both directions across sizes.

There is a different cost if I make **every** binding a new request
by replacing its right-hand side with `_`. With the correct final
call, eight more alternating pairs gave the following CPU medians.

| Holes before the call | Before | After |
|---:|---:|---:|
| 256 | 193 | 196 |
| 512 | 280 | 271 |
| 1,024 | 577 | 575 |

Time in `chapter13-frontend` alone rose from 32 to 126 to 480 ms
before and 32 to 133 to 492 ms after. This case still shows roughly
quadratic growth. A check on a long chain with just one hole at the
end would miss it. Keep this input in the inference measurements.

Run [the comparison](compare_bindings.py) from this directory on Linux.
Set `BASE` to the `a3231ae9c` driver and `HEAD` to the `575473356` driver.
Use the same CPU for both. The first command checks P0312 at the bad
call on `HEAD`, so swapping in a compiler that blames the next hole
will fail even if it rejects the program. The last two columns are
elapsed time in `chapter13-frontend`, separate from process CPU time.

```sh
python3 -B compare_bindings.py "$BASE" "$HEAD"
python3 -B compare_bindings.py "$BASE" "$HEAD" --holes --samples 8
```

## Measurements

Five samples of `python3 examples/bench.py allocators --samples 5 --json`
on the [shared setup](../PROGRAMS.md#measurements-for-04-and-05) gave a
median fresh check of 482 ms (458–618 ms), development build of 567 ms,
unchanged rebuild of 645 ms and release build of 618 ms. Every rebuild
reused all 26 typed bodies. As with the tree, the unchanged builds varied
enough that I wouldn't predict a speedup from these samples.

A release [call](README.md#work-per-call) covering 96 operations per
policy took a median of 2.69 µs (2.59–4.38 µs). That includes initialization
and failures. All six tests passed in both profiles, incremental
verification passed and the C executable ran successfully.

## Repeating the experiment

Run `python3 examples/check_scenarios.py --mutations --package allocators`
from the repository root. The [runner](../check_scenarios.py) now checks
both changes below, along with all four proof omissions.

## Proving first fit

The bitmap oracle used to catch a real gap. If the first two slots were
free, I could return the second, mark it live and leave the rest of the
map alone. All the old guarantees held. For the new [contract](src/spec.prvb#L71)
I added one statement about the map **before** the allocation.

```proverb-loose
forall |q: Nat|
    Grid(0, width, q) ==> Free(snapshots(snap!(tags)), q, width) ==> p <= q
```

`p` is the returned address. The existing guarantees already make it a
candidate. The new one says it is at most every candidate. Reading the
map after painting would remove the chosen block from that comparison.

[The search](src/impl.prvb#L139) makes the same promise starting at any
offset. The successful head case just uses the existing proof that grid
positions never go backwards. After a failed probe, [advance](src/impl.prvb#L121)
splits a candidate's grid proof. The head contradicts the failed probe.
The tail is exactly the evidence the recursive result needs. I liked
that the induction followed the candidate's proof and required no
second bitmap or arithmetic about multiples.

The [scenario](src/spec.prvb#L187) supplies an arbitrary aligned free
offset. The old `reusable` lemma rules out failure. A bare
`prove!(chosen <= limit)` gave P0312. I had to name the quantified
guarantee and apply it to the limit. That meant repeating the whole
formula in [the proof](src/impl.prvb#L633). Our [external client](tests/arena.prvb#L17)
does the same after releasing `p`. The next address is at most `p`,
even if the arena was fragmented.

| Controlled edit | Result on `6537054ed` |
|---|---|
| Prefer a later fitting block, including its valid alignment proof | P0312 at the later return |
| Keep the search intact and drop just the public ordering clause from both signatures | P0312 where the scenario asks for that clause |
| Omit each of the four scenario proofs separately | P0312 at the corresponding goal |

All six client tests passed with incremental verification in both
profiles. The LLVM release benchmark executable was byte-for-byte
identical before and after the change. In eight alternating pairs of
one-worker library checks, fresh checking went from 23 to 25 typed
bodies and unchanged checking reused all of them. Median CPU time was
1,222 vs 961 ms fresh and 982 vs 1,058 ms unchanged. The individual
differences changed sign under concurrent work. I would repeat these
on an idle machine before drawing a timing conclusion.

I also refreshed the [fresh-arena patch](initial.patch). Its three
scenario copies matched outside six proof blocks, and the patched
library passed `check --lib --deny-warnings --verify-incremental` on
the inference draft at `1582d2c86`.
