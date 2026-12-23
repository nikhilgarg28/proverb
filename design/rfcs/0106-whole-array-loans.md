# RFC 0106: Lending an array as a slice is a conversion

- **Status:** draft
- **Issue:** issues/whole-array-loans.md
- **Supersedes:** none

## Summary

Core gets one new form of call argument, an array lent as a slice:
`&p as [T]` and `&mut p as [T]`. Elaboration writes it for `a[..]` on an
array, so Core never sees the brackets. The array and the slice then have
one list of elements, and what a program knows of one it can know of the
other.

Today `a[..]` becomes the range `a[0..N]`, whose content is a different
term. Facts are lost at each `a[..]`.

It relies on an accepted decision: a slice's length is the same in every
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
sort(&mut a[..]);     // Core: sort(&mut a as [u32])
```

Core already keeps call arguments apart from places: an argument is an
operand, `&p` or `&mut p`. The conversion joins those, so there is no new
kind of place, and the rules for holds, releases and an accessor's results
do not change.

- **What it needs.** `p` is a whole place of type `[T; n]`, and `n` is a
  literal that fits `usize` or a `usize` const parameter. Both carry the
  proof that a slice's length fits, so the program gives none.
- **What the callee gets.** A slice with the elements of `p`.
- **What it uses.** The place `p`, as `&p` or `&mut p` does. It overlaps
  each element and range of `p`.
- **After `&mut`.** `p` has a fresh value `v` of type `Snap [T; n]`, as
  after `&mut p`. What the callee says of `final!(s)` is said of the
  elements of `v`.

Everything else about `a[..]` is elaboration's work:

- **A named view.** `let v = &mut a[..]` holds `a`. Where `v` is an
  argument it is converted.
- **Elements, ranges and length.** `a[..][i]` is `a[i]`, `a[..][1..2]` is
  `a[1..2]`, and `a[..].len()` is `n`. The same goes for `v`.
- **An accessor's result.** `&mut self.items[..]` as a result stays the
  range it is today, and so do the contracts of `as_slice` and
  `as_mut_slice`.
- **Other ranges.** `a[0..]`, `a[..n]` and `a[0..3]` stay ranges. `s[..]` of
  a slice stays `s`.
- **Logic.** `a[..]` is the slice with the elements of `a`, in the form the
  argument has.

**The one point of trust.** Giving `p` a value of type `Snap [T; n]` states
that the callee returns as many elements as it got. A body changes a slice
only by writing elements and ranges, by lending it to a call, accessor or
array loan, or by releasing one of those. None of these changes its length.
That is `types.slice`, and a trusted or extern function has to respect it
too. For a call on a range today, `splice` keeps the length whatever the
callee does, so Core does not lean on `types.slice` there. With this RFC it
does.

The proposed rule is `core.check.array-slice` in
[array.md](../../spec/array.md). `core.syntax.places`, `core.check.call` and
`core.dyn.steps` gain a line each, marked as proposed.

### Programs it stops accepting

```
both(&mut a[..], &mut a[3..3]);     // accepted today, for `a: [u32; 3]`
```

Two ranges are apart when one ends where the other starts, so an empty range
at the end is apart from `a[0..3]`. An array and a part of it never are. This
becomes P0307. Writing `a[0..3]` for `a[..]` keeps it accepted. No other
program is known to be lost.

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
- **An array that is an element of another**, as `m[1][..]`. After the call
  `m` is updated at `1`, and reading `m[1]` back is equal to what was
  written only by a theorem. An array that is a field has no such step.

## Rules

| Rule | Examples |
|---|---|
| `core.check.array-slice` | `litmus-packages/whole-view/array-in-field.accept.json`, `litmus-packages/whole-view/const-length.accept.json`, `litmus-packages/whole-view/element-from-slice.accept.json`, `litmus-packages/whole-view/element-to-slice.accept.json`, `litmus-packages/whole-view/empty-array.accept.json`, `litmus-packages/whole-view/empty-range.reject.json`, `litmus-packages/whole-view/fact-after-hold.accept.json`, `litmus-packages/whole-view/fact-after-write.reject.json`, `litmus-packages/whole-view/fact-between-loans.accept.json`, `litmus-packages/whole-view/length-kept.accept.json`, `litmus-packages/whole-view/named-held.reject.json`, `litmus-packages/whole-view/named-length.accept.json`, `litmus-packages/whole-view/overlap.reject.json`, `litmus-packages/whole-view/shared-overlap.accept.json`, `litmus-packages/whole-view/unstated-change.reject.json` |
| `core.syntax.places` | `litmus-packages/whole-view/fact-between-loans.accept.json`, `litmus-packages/whole-view/overlap.reject.json` |
| `core.check.call` | `litmus-packages/whole-view/fact-after-write.reject.json`, `litmus-packages/whole-view/fact-between-loans.accept.json`, `litmus-packages/whole-view/overlap.reject.json`, `litmus-packages/whole-view/shared-overlap.accept.json`, `litmus-packages/whole-view/unstated-change.reject.json` |
| `core.dyn.steps` | `litmus-packages/whole-view/empty-array.accept.json`, `litmus-packages/whole-view/length-kept.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. `a[..]` keeps the type `[T]`. No conversion is inserted where none is written. |
| Contracts, logic and proofs | Facts carry in more programs. One kind of program is lost, above. For `a[..]`, a callee no longer has to state `final!(s).len() === s.len()`. For ranges it still does. |
| Ownership and permissions | None. Access, holds and separation are those of the array. |
| Erasure and runtime behavior | None. The address of the array and the length `n`, as the range `a[0..n]` is today. |
| Modules, compilation and caching | One more form of argument in serialized Core, so the version of stored libraries changes. Terms get smaller, and a bounds proof goes away. |
| C interoperability | None. |
| Diagnostics | Overlapping loans of `a[..]` and a part of `a` are P0307, conflicting borrows. Today `a[..]` with `a[i]` asks for a proof that cannot exist (P0312). |
| Trust model and Lean model | No new trusted function. The Lean model gets the form first. See the point of trust above. |
| RFC 0103, array loans | The inverse: a slice, with a proof of its length, lent as an array. It is a place, because it is held. |

## Alternatives

**Make the conversion a place.** It could then be held and yielded by an
accessor. A held slice would have to give the array its length back, and an
accessor's caller would be trusted to keep it, so the rules for holds,
releases and returns would change. Nothing found so far needs that.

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

The conversion is not built, so nothing here ran it.

**Cost.** After the conversion, a call on `a[..]` leaves the array as a call
on `a` does today. Programs whose functions take `&mut [u32; 3]` therefore
show the size to expect. On the slice stack with PR 504, one run each:

| Program | Core output | Check time |
|---|---|---|
| 1 sort of the whole array | 31,608 B | 0.26 s |
| 5 sorts | 32,767 B | 0.26 s |
| 10 sorts | 34,261 B | 0.27 s |
| 1 sort, then 16 searches | 36,548 B | 0.25 s |

Each further sort adds about 300 B. Five sorts through `a[..]` take
707,427 B today. The programs are in `spikes/view-facts/whole-array` on the
branch `claude/view-facts-spike`.

**Acceptance.** That the examples below will check is a prediction from the
terms, not a result. In particular `element-from-slice` and
`element-to-slice` need the search to match one element of one list under
two different proofs that its index is in bounds.

The examples ran on the same compiler, which does not implement the RFC:

| Today | With the RFC | Examples |
|---|---|---|
| refused, P0312 | accepted | `fact-between-loans`, `fact-after-hold`, `element-from-slice`, `element-to-slice`, `named-length`, `array-in-field`, `const-length`, `empty-array` |
| accepted | refused, P0307 | `empty-range` |
| refused, P0312 | refused, P0307 | `overlap` |
| as proposed | | `length-kept`, `shared-overlap`, `fact-after-write`, `unstated-change`, `named-held` |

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

If accepted: the Lean model first, with accepted and rejected Core programs.
The rejected ones hold, yield, move and copy the conversion, and use a length
that does not fit. Then the Rust checker compared with the model, then
elaboration of `a[..]`, then the check time of std before and after. To
settle while building: a closure that captures a named view has to capture
the array and convert inside.
