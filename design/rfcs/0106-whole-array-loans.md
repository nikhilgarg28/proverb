# RFC 0106: A range of the whole array has the array's contents

- **Status:** accepted
- **Issue:** issues/whole-array-loans.md
- **Supersedes:** none

## Summary

`a[..]` on an array is the range `a[0..N]`. Core describes the contents of
that range, and of the array after a call on it, by terms that differ from
the array's own. Facts are lost at each `a[..]`.

This RFC gives a range that covers a whole array the array's own contents.
Core gets no new form, no new syntax and no new trusted function. Two
checking rules and one rule about aliases change. Nothing in proof search
changes.

It relies on an accepted decision: a slice's length is the same in every
version of it (`types.slice`, `core.ctx.unsized`).

The owner accepted it on 2026-12-23
([record](../decisions/covering-range-has-array-contents.md)), with the one
kind of program it stops accepting. Most of it was built as an experiment, in the Rust checker and elaboration
only. The Lean model is not changed yet.

## Motivation

```
use std::slice::{binary_search, sort};

fn find() -> bool {
    let mut a = [3u32, 1u32, 2u32];
    let key = 2u32;
    sort(&mut a[..]);
    let (found, _i) = binary_search(&a[..], &key);
    found
}
```

This is refused with P0312: `binary_search` needs its slice sorted. `sort`
did prove it, about the slice it was lent. Write `l` for the list of `a`
before the call and `v` for the final list of that slice:

| Place | Content after the call, today | With this RFC |
|---|---|---|
| `a` | `splice l 0 3 v` | `v` |
| `a[..]` | `drop 0 (take 3 (splice l 0 3 v))` | `v` |

Today both equal `v` only by a theorem about lengths. The kernel does not
see one list, and the search does not rewrite with the theorem.

The same happens between `a[..]` and `a`. A call that promises `s[0] == 7`
of `a[..]` does not meet a function that needs `a[0] == 7`, nor the other
way round.

## Design

A range `a[o1..o2]` of an array of type `[T; n]` *covers* the array when
`o1` is the constant 0 and `o2` is `n` itself: the same constant, or the
same const parameter. So `a[..]`, `a[0..]` and, for `n = 3`, `a[0..3]` all
cover `a`. Core looks at the value each bound has where the range is used.
A local that holds the literal `3` covers. `a[0..1 + 2]` does not, and
neither does `a[0..k]` with a proof that `k === 3`: nothing is computed or
proved. In `a[..][..]` the inner range covers, and the outer one is an
ordinary range of a slice.

- **Reading.** The content of a range that covers `a` is the list of `a`.
- **Lending by `&mut`.** After the call, or the release of an accessor
  call, `a` has a fresh value `v` of type `Snap [T; n]`, as after `&mut a`.
  What the callee says of `final!(s)` is said of the elements of `v`. If one
  call also lends an empty range of `a`, its writes apply in argument order,
  as today.
- **A named view.** `let v = &mut a[..]` holds `a`, so in Core `v` has type
  `[T; n]`, and each use of `v` as a slice is the range of `v` that covers
  it. A closure that captures `v` captures the array. Facts proved through `v` then
  hold of `a` when `v` ends.
- **Logic.** `a[..]` in a contract is the same list.

Everything else about ranges stays. A covering range still has its bounds
proof, its path, its rules for overlap and its run-time meaning.

**The one point of trust.** Giving `a` a value of type `Snap [T; n]` states
that the callee returns as many elements as it got. A body changes a slice
only by writing elements and ranges, by lending it to a call, accessor or
array loan, or by releasing one of those. None of these changes its length.
That is `types.slice`, and a trusted or extern function has to respect it
too. Today `splice` keeps the length whatever the callee does, so Core does
not lean on `types.slice` there. With this RFC it does.

### A program it stops accepting

```
fn fill(a: &mut [u32; 3], hi: usize, s: &[u32])
    needs(@(hi <= 3)) gives(@(final!(a)[0..hi] === s)) { .. }

fill(&mut a, 3, &s);
same(&a[..], &s);      // needs its two slices equal: accepted today
```

`fill`'s contract has a range up to a parameter, so it does not cover, and
it stays `drop 0 (take hi l)` when the call puts `3` for `hi`. The caller's
`a[..]` is `l`. Today both are the first term. With any smaller `hi` nothing
changes. The same happens for a requirement, and for const parameters. The
caller then has to prove the step, that taking all of a list gives the list.

The choice can not be made again at the call: the two terms are equal by a
theorem, so a contract checked with one is not a contract with the other.
This is the price of the rule, and the main thing to weigh. No use of it was
found in std.

### What it does not do

- **`Vec` and other owners.** Their view is a function call, and Core does
  not know that it returns the owner's elements. Elaboration can restate
  the facts along the equation in the function's contract. That needs no
  rule and was prototyped (see Alternatives). It is separate work.
- **Facts about all indices, between `a` and `a[..]`.** In logic `a.len()`
  of a `[T; 3]` is the literal `3`, and `s.len()` is the length of a list.
  So `forall |j: Nat| j < a.len() ==> ..` and the same for `a[..]` differ
  in their hypothesis. Facts carried from one `a[..]` to the next are not
  affected, nor are facts about single elements. This needs its own
  decision about what `a.len()` means in logic.
- **Other ranges.** `sort(&mut a[0..2])` then `&a[0..2]` still loses facts.
- **An array at an unknown index of another**, as `m[i][..]`. After the call
  `m` is updated at `i`, and reading `m[i]` back equals what was written
  only by a theorem. Where the outer list and the index are known, as
  `m[1][..]` on a local array of arrays, it computes and facts carry. An
  array that is a field has no such step.

## Rules

The new sentences are in [13-core.md](../../spec/13-core.md), in the rules
the table below names. `core.check.apart` does not change. Its examples show
that covering ranges overlap as before.

| Rule | Examples |
|---|---|
| `core.check.element` | `litmus-packages/whole-view/array-in-field.accept.json`, `litmus-packages/whole-view/computed-bound.reject.json`, `litmus-packages/whole-view/const-length.accept.json`, `litmus-packages/whole-view/element-from-slice.accept.json`, `litmus-packages/whole-view/element-to-slice.accept.json`, `litmus-packages/whole-view/empty-array.accept.json`, `litmus-packages/whole-view/fact-after-write.reject.json`, `litmus-packages/whole-view/fact-between-loans.accept.json`, `litmus-packages/whole-view/index-from-slice.accept.json`, `litmus-packages/whole-view/local-bound.accept.json`, `litmus-packages/whole-view/other-spellings.accept.json`, `litmus-packages/whole-view/parameter-bound.reject.json`, `litmus-packages/whole-view/part-kept.reject.json`, `litmus-packages/whole-view/returned-view.accept.json` |
| `core.check.call.part` | `litmus-packages/whole-view/array-in-field.accept.json`, `litmus-packages/whole-view/const-length.accept.json`, `litmus-packages/whole-view/element-from-slice.accept.json`, `litmus-packages/whole-view/fact-after-write.reject.json`, `litmus-packages/whole-view/fact-between-loans.accept.json`, `litmus-packages/whole-view/length-kept.accept.json`, `litmus-packages/whole-view/part-kept.reject.json`, `litmus-packages/whole-view/unknown-index.reject.json`, `litmus-packages/whole-view/unstated-change.reject.json` |
| `core.check.alias` | `litmus-packages/whole-view/fact-after-hold.accept.json`, `litmus-packages/whole-view/named-held.reject.json`, `litmus-packages/whole-view/named-length.accept.json`, `litmus-packages/whole-view/returned-view.accept.json` |
| `core.check.apart` | `litmus-packages/whole-view/empty-range.accept.json`, `litmus-packages/whole-view/overlap.reject.json`, `litmus-packages/whole-view/shared-overlap.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | Facts carry in more programs, and one kind of program is lost, above. For a covering range, a callee no longer has to state `final!(s).len() === s.len()`. For other ranges it still does. |
| Ownership and permissions | None. A named view holds the whole array, as the range does today for every use but an empty range beside it. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | No new serialized form. Stored libraries are checked again, since contents change. Terms get smaller. |
| C interoperability | None. |
| Diagnostics | None. |
| Trust model and Lean model | No new trusted function. The Lean model gets the rule first. See the point of trust above. |
| RFC 0103, array loans | The inverse: a slice, with a proof of its length, lent as an array. Unaffected. |

## Alternatives

**A conversion in Core**, `&mut a as [T]`, which elaboration writes for
`a[..]`. This was the previous draft. It works for the example, but it gives
Core two ways to write the whole of an array, the conversion and `a[0..3]`,
and facts are lost between them. An accessor that returns `&mut self.items[..]`
yields a range, so by the previous draft its contract `r === self.items[..]`
would have stopped checking, std's `as_slice` included. The review found
these programs.

**Leave it, and name the view.** `let v = &mut a[..]`, then `v` for both
calls, checks today. But the direct program is what people write first, and
facts still do not pass between `a` and `a[..]`.

**Restate the facts in elaboration.** Prototyped on the branch
`claude/view-facts-spike`. When a loan starts or ends, elaboration proves
each known fact again for the other list. Core stays as it is, and it is
the way to serve `Vec`. For arrays it was too costly: every `a[..]` restates
every fact, and one test of std's slices, with 15 searches of two arrays,
ran out of memory at 14 GB. Restating only when a `&mut a[..]` ends is cheap
and makes the example check, but facts between `a` and `a[..]` are lost.

**Rewrite in proof search.** Every search would try one more step, which
slows programs that never lend an array. The owner asked on 2026-12-23 that
the default search not get more complex.

**Reduce `drop 0 (take n l)` in the kernel.** It is not `l` by computation
when `l` is a variable, so this needs a new equation in both kernels. That
is a larger addition to what is trusted.

## Evidence

The experiment is the branch `claude/whole-range-spike`, on the slice stack
with PR 504. It has the reading and lending rules and the meaning in logic,
in about 135 lines of Core and elaboration. It does not have the rule for
named views, nor any Lean.

- **Examples.** 21 of the 23 have the outcome this RFC proposes. The other
  two, `fact-after-hold` and `named-length`, need the rule for named views
  and are still refused. Seven that are refused today check.
  `fact-after-hold` first ended its block with `sort(&mut v);`, which no
  rule for arrays could accept: a fact made by a statement ends with its
  block, for a slice as well. It now calls `sort` as the block's tail.
- **What is lost.** std checks without a change. No program changed from
  accepted to refused among 107 probes and the 15 litmus files that use a
  range. The last review then wrote four programs that did, all of the kind
  shown above. It found no false statement accepted.
- **Not shown.** Facts after the release of an accessor that was lent
  `&mut a[..]`: the one program tried is refused today and by the
  experiment, for a reason not found.
- **Size.** `sort(&mut a[..])` repeated on one array:

| Sorts | Core output today | With the experiment |
|---|---|---|
| 1 | 48,569 B | 35,109 B |
| 5 | 707,417 B | 77,452 B |
| 8 | 2,085,017 B | 109,217 B |

- **Time.** A clean check of std took as long as today: 17.8 s and 18.0 s
  on average, two runs each. 16 searches of two arrays of `Option` and
  `Result` values took 20.1 s and 0.7 GB against 21.8 s and 0.8 GB today.
  The first version of the experiment took 27.7 s there. It wrote out the
  proof that the slice's length fits `usize`, which repeated the array's
  list, and Core inferred its type at every use. The proof has to go through
  `Nat.le_of_eq'` and `Nat.le_trans`, which the prelude has.
- **Tests.** The 41 tests of std's slices pass, also the one that ran out of
  memory with facts restated in elaboration.

## Prior art

Rust converts `&mut [T; N]` to `&mut [T]` by an
[unsized coercion](https://doc.rust-lang.org/reference/type-coercions.html#unsized-coercions),
and `a[..]` is a call of `Index` with a full range. Neither has contracts to
keep. Other verifiers for Rust have not been studied for this draft.

## Unresolved questions

The decision is recorded in
[the issue](../../issues/whole-array-loans.md). It blocks nothing: the slice
and array work can merge without it.

If accepted: the Lean model first, with accepted and rejected Core programs,
among them a range whose bound only equals `n` by a proof. Then the Rust
checker compared with the model, then elaboration with named views, then the
check time of std before and after. To settle while building: a closure that
captures a named view has to capture the array.
