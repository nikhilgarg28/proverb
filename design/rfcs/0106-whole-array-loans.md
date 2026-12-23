# RFC 0106: A whole-array loan keeps the array

- **Status:** draft
- **Issue:** issues/whole-array-loans.md
- **Supersedes:** none

## Summary

`&a[..]` and `&mut a[..]` lend a whole array as a slice. Today Core treats
them as the range `a[0..N]`, so what a callee proves about the slice it
was lent is lost at the next `a[..]`. This RFC makes `a[..]` its own form
of place: the array itself, read as a slice. Facts then carry from one
loan to the next with no proof step.

It relies on a rule that is already accepted: a slice's length is the same
in every version of it (`types.slice`, `core.ctx.unsized`). It changes no
accepted decision, no syntax and nothing in proof search. Nothing here is
implemented. The wording proposed for `spec/13-core.md` is below; the
chapter is unchanged until the owner decides.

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

This is refused with P0312: `binary_search` needs its slice sorted, and
nothing says that `a[..]` is. `sort` did prove it, about the slice it was
lent. Write `l` for the list of `a` before the call and `v` for the final
content of that slice. Afterwards Core has these contents:

| Place | Content now | What `sort` proved |
|---|---|---|
| `a` | `splice l 0 3 v` | |
| `a[..]` | `drop 0 (take 3 (splice l 0 3 v))` | `sorted v` |

The two lists are equal only because `v` has three elements. That is a
theorem and not a computation, so the kernel does not see that they are
one list, and the search does not rewrite with it.

Two forms already work. A slice parameter `s` keeps its facts, since
`s[..]` is `s`. So does a view with a name:

```
let v = &mut a[..];
sort(&mut v);
let (found, _i) = binary_search(&v, &key);
```

## Design

A place gets one new form. For a place `p` of type `[T; n]`, `p[..]` is
the whole of `p` as a slice.

- **Reading.** The content of `p[..]` is the list of `p`'s content, with
  the proof that `n` fits `usize`.
- **Lending by `&mut`.** After the call, the content of `p` is a fresh
  variable `v` of type `Snap [T; n]`. Where the callee's `gives` say
  `final!(s)`, they are read at the list of `v`.
- **Holding.** `hold x = &mut p[..]` keeps `p`'s content, an array's. `x`
  has type `[T]`, and reading it gives that array's list. Writes to an
  element or a range of `x`, and passing `x` on by `&mut`, change the
  content as they change an array's. `release x` puts it back in `p`.

In the example `a` then holds `v`. Both the slice `sort` proved sorted and
the slice `binary_search` is given are the list of `v`: the same term.

`p[..]` needs no bounds proof. It overlaps every element and range of `p`,
as `p` does. `a[0..3]` stays a range, even where it covers the array.
`s[..]` of a slice `s` stays `s`.

**Why the callee cannot break it.** Typing the fresh content as an array
states that the callee returns as many elements as it was given. A body
changes a slice only by writing elements and ranges, or by passing it on.
None of these changes the length, which is what `types.slice` states.
Today's content for a lent range relies on the same fact:
`splice l lo hi v` always has the length of `l`, whatever `v` has.

### Proposed wording

`core.check.element` gains, after its sentence on range places:

> A whole view `p[..]` needs `p` of type `[T; n]` and no proof. Its type is
> `[T]` and its content is the list of `p`'s content.

`core.check.call.part` gains, after its list of parts:

> For a whole view `p[..]` the fresh variable `v` has type `Snap [T; n]`
> and replaces `p`'s content. The final content of the argument is the
> list of `v`.

`core.check.hold` gains:

> A hold of a whole view `p[..]` has the content of `p`, and reads as its
> list.

`core.check.apart` treats `p[..]` as `p`.

## Rules

| Rule | Examples |
|---|---|
| `core.check.element` | `litmus-packages/whole-view/fact-between-loans.accept.json`, `litmus-packages/whole-view/fact-after-write.reject.json` |
| `core.check.call.part` | `litmus-packages/whole-view/fact-between-loans.accept.json`, `litmus-packages/whole-view/fact-after-write.reject.json` |
| `core.check.hold` | `litmus-packages/whole-view/fact-after-hold.accept.json`, `litmus-packages/whole-view/overlap.reject.json` |
| `core.check.apart` | `litmus-packages/whole-view/shared-overlap.accept.json`, `litmus-packages/whole-view/overlap.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. `a[..]` keeps the type `[T]`. |
| Contracts, logic and proofs | More programs are accepted. A `final!(s).len() === s.len()` in a callee's `gives` is no longer needed for whole-array loans; it still is for ranges. In logic, `a[..]` means the same list, written in fewer terms. |
| Ownership and permissions | None. Holds, modes and separation are those of `p`. |
| Erasure and runtime behavior | None. A whole view is the address of the array and the length `n`, as the range is today. |
| Modules, compilation and caching | Core's serialized places get one form, so stored library results change version. Terms get smaller, and there is no bound to prove. |
| C interoperability | None. |
| Diagnostics | None new. |
| Trust model and Lean model | No new trusted function. The Lean model needs the place form, its content, and its part in calls, holds and separation, before the compiler. |
| RFC 0103, array loans | The inverse direction: it lends a slice as an array. `as_mut_array` of a whole view gives back the array's own content. |

## Alternatives

**Leave it, and name the view.** No work, and the named form above checks
today. But the direct program is what people write first, and its error
does not point to the workaround.

**Add a step to proof search.** The search could rewrite
`drop 0 (take n (splice l 0 n v))` to `v` when it can prove `v`'s length.
No rule changes. Every search would try one more rewrite, which slows
compiles for programs that never lend an array, and the owner asked on
2026-12-23 that the default search not get more complex.

**Give the length as a fact.** After any `&mut` loan of a slice, Core could
add `len(new) === len(old)`. This would help ranges and slice parameters
too, and callees could stop stating it. On its own it does not fix the
example: the two lists would still be equal only by a theorem. It also
adds a fact to every body that lends a slice, which the search then reads.

## Prior art

Rust has no contracts to keep, and there `&mut a[..]` is an ordinary call
of `IndexMut` with a full range. The verifiers for Rust are the closer
comparison, and have not been studied for this draft.

## Unresolved questions

The choice between this rule and the alternatives is recorded in
[the issue](../../issues/whole-array-loans.md). The recommendation is this
rule. It blocks nothing: the slice and array work can merge without it.

If accepted, the order is the Lean model with accepted and rejected Core
programs, then the Rust checker compared with it, then elaboration of
`a[..]` on an array. The check time of std is measured before and after.

The examples were run on the current compiler. `fact-between-loans` and
`fact-after-hold` are refused today with P0312, as the motivation says.
`shared-overlap` is accepted and `fact-after-write` is refused, as marked.
`overlap` is refused with P0312, since a range and an element can be
apart, and would be refused with P0307.
