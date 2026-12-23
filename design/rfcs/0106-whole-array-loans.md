# RFC 0106: Lending an array as a slice is a conversion

- **Status:** draft
- **Issue:** issues/whole-array-loans.md
- **Supersedes:** none

## Summary

Core gets one new form, the conversion of an array place to a slice:
`p as [T]`. Elaboration writes it for `a[..]` on an array, so Core never
sees the brackets. The array and the slice then have one list of elements,
and what a program knows of one it knows of the other.

Today `a[..]` becomes the range `a[0..N]`, whose content is a different
term. Facts are lost at each `a[..]`.

It relies on an accepted rule: a slice's length is the same in every
version of it (`types.slice`, `core.ctx.unsized`). It changes no accepted
decision, no syntax and nothing in proof search. It is not implemented.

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

`[T; n]` to `[T]` is a change of type that keeps the place, as in Rust.
`a[..]` is how a program writes it. So elaboration turns the spelling into
the conversion, and Core has a rule for the conversion.

```rust
sort(&mut a[..]);     // Core: sort(&mut (a as [u32]))
```

`p as [T]`, for a place `p` of type `[T; n]`:

- **Type and content.** It has type `[T]` and the elements of `p`. That `n`
  fits `usize` is known from the type, so there is nothing to prove.
- **Path.** It is the place `p`. It overlaps `p`, each element and each
  range of `p`, with no change to `core.check.apart`.
- **Passing it by `&mut`.** Afterwards `p` has a fresh value `v` of type
  `Snap [T; n]`, exactly as after passing `p` by `&mut`. What the callee
  says of `final!(s)` is said of the elements of `v`.
- **Naming it.** `let v = &mut a[..]` holds `a`, and each use of `v` as a
  slice is `v as [T]`. `core.check.hold` and `core.check.release` do not
  change.
- **Yielding it.** An accessor may yield `self.items[..]`. Its release
  restores the array by the same fresh value.

It is never part of a longer place. `a[..][i]` is `a[i]`, and
`a[..][1..2]` is `a[1..2]`. It cannot be moved, copied or assigned. A
written `a[0..3]` stays a range, even where it covers the array, and `s[..]`
of a slice stays `s`.

In logic, `a[..]` is the slice with the elements of `a`, in the same form.

**Why the callee cannot break it.** Giving `p` a value of type
`Snap [T; n]` states that the callee returns as many elements as it got. A
body changes a slice only by writing elements and ranges or by passing it
on, and none of these changes its length. That is `types.slice`, which a
trusted or extern function has to respect too. Today's `splice` keeps the
length whatever the callee does, so it does not lean on that rule here.
This RFC does, which is the one point of trust to look at.

The proposed rule is `core.check.array-slice` in
[array.md](../../spec/array.md).

### What it does not do

- **`Vec` and other owners.** Their view is a function call, and Core does
  not know that it returns the owner's elements. Elaboration can restate
  the facts along the equation in the function's contract. That needs no
  rule, and was prototyped (see Alternatives). It is separate work.
- **Facts about all indices, between `a` and `a[..]`.** In logic `a.len()`
  of a `[T; 3]` is the literal `3`, and `s.len()` is the length of a list.
  So `forall |j: Nat| j < a.len() ==> ..` and the same for `a[..]` differ
  in their first hypothesis. Facts carried from one `a[..]` to the next
  are not affected, nor are facts about single elements. This needs its
  own decision about what `a.len()` means in logic.
- **Ranges.** `sort(&mut a[0..2])` then `&a[0..2]` still loses facts.

## Rules

| Rule | Examples |
|---|---|
| `core.check.array-slice` | `litmus-packages/whole-view/fact-between-loans.accept.json`, `litmus-packages/whole-view/fact-after-hold.accept.json`, `litmus-packages/whole-view/element-from-slice.accept.json`, `litmus-packages/whole-view/element-to-slice.accept.json`, `litmus-packages/whole-view/length-kept.accept.json`, `litmus-packages/whole-view/shared-overlap.accept.json`, `litmus-packages/whole-view/fact-after-write.reject.json`, `litmus-packages/whole-view/unstated-change.reject.json`, `litmus-packages/whole-view/overlap.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. `a[..]` keeps the type `[T]`. No conversion is inserted where none is written. |
| Contracts, logic and proofs | More programs are accepted. For `a[..]`, a callee no longer has to state `final!(s).len() === s.len()`. For ranges it still does. |
| Ownership and permissions | None. Access, holds and separation are those of the array. |
| Erasure and runtime behavior | None. The address of the array and the length `n`, as the range `a[0..n]` is today. |
| Modules, compilation and caching | One more form of place in serialized Core, so the version of stored libraries changes. Terms get smaller, and a bounds proof goes away. |
| C interoperability | None. |
| Diagnostics | Overlapping loans of `a[..]` and `a[i]` are P0307, conflicting borrows, where today they ask for a proof that cannot exist (P0312). |
| Trust model and Lean model | No new trusted function. The Lean model gets the form first. See the point of trust above. |
| RFC 0103, array loans | The inverse: a slice, with a proof of its length, lent as an array. Both keep the path and change the type. |

## Alternatives

**Leave it, and name the view.** `let v = &mut a[..]`, then `v` for both
calls, checks today. But the direct program is what people write first, and
facts still do not pass between `a` and `a[..]`.

**Restate the facts in elaboration.** Prototyped on the branch
`claude/view-facts-spike`. When a loan starts or ends, elaboration proves
each known fact again for the other list. Core stays as it is, and it is
the way to serve `Vec`. For arrays it was too costly: every `a[..]` restates
every fact, and one test of std's slices, with 15 searches of two arrays,
ran out of memory at 14 GB. It also missed facts about single elements from
`a[..]` to `a`.

Restating only when a `&mut a[..]` ends is cheap and makes the example
check. Facts between `a` and `a[..]` are still lost.

**Rewrite in proof search.** Every search would try one more step, which
slows programs that never lend an array. The owner asked on 2026-12-23 that
the default search not get more complex.

**Reduce the range in the kernel.** `drop 0 (take n l)` is not `l` by
computation when `l` is a variable, so this needs a new equation in both
kernels. That is a larger addition to what is trusted.

## Evidence

The conversion is not built. After it, a call on `a[..]` leaves the array
as a call on `a` does today, so programs whose functions take
`&mut [u32; 3]` show what to expect. On the slice stack with PR 504:

| Program | Core output | Check time |
|---|---|---|
| 1 sort of the whole array | 31,608 B | 0.24 s |
| 5 sorts | 32,767 B | 0.24 s |
| 10 sorts | 34,261 B | 0.27 s |
| 1 sort, then 16 searches | 36,548 B | 0.25 s |

Each further sort adds about 300 B. Through `a[..]` today, five sorts take
707,414 B. Facts about the order and about single elements carry between
those calls, and are gone after a write to `a[0]`.

The examples of this RFC ran on the same compiler. `fact-between-loans`,
`fact-after-hold`, `element-from-slice` and `element-to-slice` are refused
today with P0312 and would be accepted. `overlap` is refused with P0312 and
would be refused with P0307. The other four already have their outcome.

## Prior art

Rust converts `&mut [T; N]` to `&mut [T]` by an
[unsized coercion](https://doc.rust-lang.org/reference/type-coercions.html#unsized-coercions),
which it inserts where a slice is expected. Here the program writes
`a[..]`, and nothing is inserted. Other verifiers for Rust have not been
studied for this draft.

## Unresolved questions

The decision is recorded in
[the issue](../../issues/whole-array-loans.md). It blocks nothing: the slice
and array work can merge without it.

If accepted: the Lean model with accepted and rejected Core programs, then
the Rust checker compared with it, then elaboration of `a[..]`, then the
check time of std before and after. To verify while building: a closure that
captures a named view, which has to capture the array and convert inside.
