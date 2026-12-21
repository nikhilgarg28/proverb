# RFC 0093: Iterator adapters and consumers in std

- **Status:** draft
- **Issue:** issues/iterator-combinators.md
- **Supersedes:** none

## Summary

```
use std::iter::Iterator;
use std::perm::Abort;

fn total(rate: u32) -> u32 needs(&Abort) {
    (0u32..8u32).map([rate] |x| x.wrapping_mul(rate)).sum()
}

fn first_three() -> Option<u32> {
    (0u32..8u32).filter(|x| x < 5u32).take(3usize).checked_sum()
}
```

[Chapter 93](../../spec/93-proposed-iterator-combinators.md) describes
the original fifteen methods. The implementation branch covers the 61
stable Iterator method names in the pinned Rust inventory. The
[std API](../../std/iter/api.prvb) gives the signatures and the
[implementation](../../std/iter/body.prvb) defines pull order and state.
The inventory measures method coverage. Collection integration, arbitrary
specialization and general sequence proofs remain separate work.

The examples use [RFC 0091](0091-direct-captures.md) and
[explicit lending](0092-receiver-lending.md). Iterator is in the prelude.
Ranges support direct iteration. The collection examples below illustrate
future entry points.

## Motivation

Here `xs` is a collection whose shared handle provides `iter`. A caller
opens the loan around the reduction.

```
using xs.lend() as r {
    r.iter().map(|x| x.price).sum()
}
```

The result type follows from the price. The caller supplies abort authority
for overflow. With `.checked_sum()`, a failed addition returns None.
A borrowed numeric item needs an explicit read, for example
`r.iter().map(|x| x.get()).checked_sum()`. The ambient lifetime permission
is borrowed during each read. The terminal result can leave the scope.

A programmer also needs to know which calls retain a callback.

```
using xs.lend() as r {
    r.iter().any([&allowed] |x| allowed.contains(&x.id))
}

using xs.lend() as r {
    using allowed.lend() as a {
        r.iter().filter([a] |x| a.contains(&x.id)).checked_count()
    }
}
```

The first call finishes with the borrowed callback. The second adapter
stores the handle and borrows its permission when stepped. A direct
`[&allowed]` in `filter` would escape the constructor call. Explicit
`using` also lets a programmer name an adapter across statements.
There is no `.access` or capture conversion.

## Design

| Method | Argument | Result |
|---|---|---|
| `map` | Stored mapper consuming T | Iterator of U |
| `filter` | Stored predicate borrowing T | Iterator of T |
| `filter_map` | Stored mapper returning Option of U | Iterator of U |
| `take` | usize pull budget | Iterator of T |
| `zip` | Iterator of U | Iterator of pairs (T, U) |
| `chain` | Iterator of T | Iterator of T |
| `fold` | Initial A and immediate callback on A and T | A |
| `for_each` | Immediate callback on T | Unit |
| `any`, `all` | Immediate test borrowing T | bool |
| `find` | Immediate test borrowing T | Option of T |
| `sum`, `checked_sum` | S implements SumItem<T> | S or Option of S |
| `count`, `checked_count` | Any supported item | usize or Option of usize |

Consuming defaults require `Self: Discard`. Short-circuiting searches
such as `any`, `all` and `find` take `&mut self` and leave the remainder
available.
A linear iterator can still implement the stepping protocol. An explicit `into_iter()` is enough
for a collection on the right of a binary adapter. Loop heads likewise require an
iterator, with explicit conversion or a surrounding loan where needed.
No blanket implementation over all types is needed.

### One public name for by-value conversion

Use `std::iter::IntoIterator` in the prelude and re-export it at
`std::IntoIterator`. Today the [root export](../../std/lib.prvb) already
aliases `std::iter::Consume`. A rename changes imports and diagnostics.
Keep one declaration and the internal `consume` lang item. Migrate the
prelude table, explicit imports, examples and the wording of
`gen.std.iter` together. A temporary compatibility
alias, if needed, must resolve to the same declaration.

### Option A — every iterator converts to itself

The attraction is a single input bound for both collections and running
iterators. For example, a later `zip` could take a `J: IntoIterator`,
store `J::IntoIter` and convert once at construction. It would also need
permission to discard the stored iterator. The following is an experiment,
separate from the proposed signatures in chapter 93.

```
trait IntoIterator {
    type IntoIter: ?Discard + Iterator;
    fn into_iter(self) -> Self::IntoIter;
}
trait Iterator: IntoIterator<IntoIter = Self> {
    // Existing members unchanged.
}
fn resume<I: ?Discard + Iterator>(it: I) -> I { it.into_iter() }
```

The [trait graph rule](../../spec/44-proposed-impl-termination.md)
follows the supertrait edge from Iterator to IntoIterator. It does
not follow the bound on the associated type back to Iterator. The
declarations therefore pass the cycle check. Relaxing the implicit
Discard bound on IntoIter would let linear iterators name themselves.
Audit clients that currently discard a conversion result before doing so.

I checked the following reduced cases with `proverb check` at
`3d64d0f9`. Use fresh names to isolate ordinary trait checking from
the iteration lang items. Start with this passing library.

```
trait Convert { type Out: Walk; fn conv(self) -> Self::Out; }
trait Walk: Convert<Out = Self> { fn value(&self) -> u32; }
struct Cursor { n: u32 }
impl Convert for Cursor {
    type Out = Cursor;
    fn conv(self) -> Cursor { self }
}
impl Walk for Cursor { fn value(&self) -> u32 { self.n } }
fn forward<I: Walk>(it: I) -> I { it.conv() }
```

Add each of the following cases independently. Both fail with P0225.

```
struct Wrap<I> { inner: I }
impl<I: Walk> Convert for Wrap<I> {
    type Out = Wrap<I>;
    fn conv(self) -> Self { self }
}
impl<I: Walk> Walk for Wrap<I> {
    fn value(&self) -> u32 { self.inner.value() }
}
```

```
fn read<C: Convert>(c: C) -> u32 {
    let it = c.conv();
    it.value()
}
```

1. The [implementation check](../../compiler/crates/types/src/founded.rs)
   must resolve the sibling generic implementation to establish
   `<Wrap<I> as Convert>::Out = Wrap<I>`. Its
   [direct lookup](../../compiler/crates/types/src/projection.rs) only
   considers a generic implementation when checking that implementation
   itself. Resolve the projection through the unique applicable impl
   under its bounds, preserving the termination checks.
2. At the call site, `C::Out: Walk` must supply the inherited equality
   `<C::Out as Convert>::Out = C::Out`. Propagate equalities when using
   an associated type's bounds. Avoid recursively expanding every output
   projection up front.

Removing the equality and the now unjustified `forward` makes both
cases pass together. That weaker design loses the return type guarantee.
Keep negative tests for a missing conversion and for a cursor converting
to a different type. Both already fail with P0225.

### Can identity be automatic?

A default method fills a method slot in an existing implementation.
It cannot supply a missing supertrait implementation. In the example,
putting `{ self }` on `Convert::conv` fails with P0200 because the
[default body](../../spec/07-generics.md) must also work for a collection
whose Out differs from Self. A same-named method on Walk supplies no
Convert evidence. A blanket `impl<I: Walk> Convert for I` fails both
the smaller-type check (P0236) and the blanket restriction (P0238).
The unique blanket exception would exclude collection implementations.

Even the passing equality only fixes a **type**. Replacing `self` with
`Cursor { n: 0 }` passes checking and resets a partially consumed cursor.
Keep direct stepping in `for` so a conversion cannot restart a loop or
introduce effects. Test after one pull, including a named iterator
stepped in place. Keep borrowed heads under their existing scope rules.

**Recommendation.** Ship the rename independently. Keep Iterator and
IntoIterator separate for this draft. Generate ordinary identity impls
in the [range template](../../std/ops/range.template) and write one per
generic adapter, covering every instantiation. These std impls are a follow-up recommendation.
The following explicit bound passed `proverb check` with today's std.

```
fn forward<I: Iterator + std::IntoIterator<IntoIter = I>>(it: I) -> I {
    it.into_iter()
}
```

Revisit Option A after both probes pass. It would require migrating every existing
iterator, including any dual implementation with a different output.

For a future automatic solution, consider opt-in generation of a companion
impl alongside a written trait impl. Copy its parameters and bounds,
emit `type IntoIter = Self` and the literal identity body, and check
coherence and obligations like handwritten code. Reject a duplicate.
This saves authors the repeated definition without introducing overlapping
blankets. Generation alone gives generic callers no extra bound. If the
language ever replaces direct stepping with conversion, first require
a guaranteed effect-free identity for iterators, including user types.

### Implementation audit

The reduced blanket identity still fails with P0236 and P0238. Keep
explicit identities for ranges and the public `Iter` wrapper. A custom
cursor can implement `std::IntoIterator` explicitly. A generic caller
that needs identity must state the equality bound. A loop steps its
iterator directly.

Constrained defaults returning owned values support overrides. The
`by_ref` default yields a place and uses static dispatch. A reduced
`fn view(&mut self) -> &mut Self where Self: Alias` override fails with
P0300. Removing the bound alone still fails the default signature check.
Both [Lean](../../lean/Proverb/CoreSpec/Kernel.lean) and
[Core](../../compiler/crates/core/src/chapter13/check.rs) compare owned
results for defaults. Supporting place-returning defaults needs matching
rules for the result modes, the roots held through the call and their
release on every exit.

`Back` extends `Iterator` and reuses its item and permissions. The two
ends share progress. `inspect` and `successors` borrow their inputs.
`peek_ref` lends the cached option, so a non-Copy item stays available
after a rejected `next_if`. The owned `peek` convenience requires Copy.

### What a call actually does

```
(0u32..8u32).map(|x| x.wrapping_mul(2u32)).take(3usize).checked_sum()
```

The expression constructs a range, moves it and a fieldless mapper into
Map, then moves Map and a budget into Take. The sum starts at zero.
Three successful pulls yield 0, 2 and 4. The fourth call to Take returns
None without consulting Map. The expected result is Some(6). A fourth
mapper call would be observable for a stateful callback, even if the
consumer discarded its result.

Use `map` for ownership transfer, `filter` to keep an original value,
and `filter_map` to combine transformation and omission. Distinguish
a mapper returning None from the source returning None. The former
continues the search. `zip` pulls left first and can lose one unmatched
left item. `chain` permanently switches sides on the first left None.
These choices also define behavior for an iterator that resumes after
None. See the [step table](../../spec/93-proposed-iterator-combinators.md#stepping).

### Permissions and arithmetic

The build uses `?Discard + Fungible` on `Iterator::Needs`.
An implicit Discard constraint would exclude [Alive](../../std/lifetime/lifetime.prvb).
Audit generic clients that currently rely on discarding an owned
`I::Needs`. Add an explicit Discard bound there if needed. No change to
`Iterator::Item` is proposed. Inputs that cannot be discarded need a
separate finish protocol before operations such as `take(0)` can own them.

A mapped iterator with source requirements P and callback requirements Q
has requirements (P, Q). A terminal method borrows those requirements even
when no item will be produced. Use ordinary pair evidence, recursively
project shared loans and reuse a shared leaf when both sides require it.
An immediate callback borrows its own ambient requirements under RFC 0091.
No adapter can manufacture a token or serialize it into the callback.
Do not assume every Fungible argument erases.

For stored callbacks, `Predicate`, `Choose`, `Visit`, `Scanner`, `Select`,
`Expand`, `Mapper`, `Produce` and `Generate` each declare `Needs`.
A source generator determines its item through its associated `Output`.
`zip` and `chain` combine both sources. `flatten` includes its inner
source and `flat_map` adds the expansion callback. The same requirements
apply to reverse pulls where supported. An exclusive tuple permission
must come from one whole mutable place.

For integer sum, the accumulator can differ from the item type.
`SumItem<T>` selects the input type for an accumulator. The corresponding
product trait is `ProductItem<T>`. Use the library's
`checked_add` and short-circuit on the first failed prefix. For example,
summing 120, 10, -10 as i8 fails at the second item even though the final
mathematical sum fits. The convenience forms require `&Abort`, consistent
with [RFC 0003](../decisions/rfc-0003-accepted-allocator-at-each-call.md).
The checked forms impose no additional abort requirement. Item producers
can still require one. `fold` permits explicit wrapping, widening or a
different identity. Defer floating-point reassociation and proofs of a
bounded sum. Neither is implied by an arbitrary `Iterator::step`.

### Implementation notes

1. Start with a range and a checked reduction. Implement `SumItem` for
   generated integer types through the integer template. Factor the two
   failure policies through a private checked helper to avoid dispatch
   through a potentially overridden default. Ensure both paths release
   the same owned state before reporting failure. Drop behavior must be
   observable in tests.
2. Implement Map as a record containing I and F. A step takes a mutable
   loan of the source, then a separate mutable loan of the callable on
   Some. Filter uses a loop, ending the predicate's borrow before
   returning or dropping the candidate. No recursive call per skip.
   FilterMap carries B as a type argument determined by the output
   equality. Zip and Chain need two inputs, Take a remaining budget,
   Chain a phase bit. No intermediate collection is required.
3. For each adapter supply the four logical members and prove `next`.
   A useful invariant projects each input's `within` and adds the budget
   or phase invariant. For many skipped steps, prove preservation for
   **every** possible origin o. If `within(o, before)` then
   `within(o, after)` follows by applying `within_step` after each pull,
   including the final None. Compose these implications in the filter
   loop. This does not require transitivity of `within`. An untouched
   child keeps the same model. For Take, prove no step increases the
   budget. For Chain, prove the right phase never returns to the left.
4. Keep operational guarantees distinct from propositions available to
   clients. Map can relate one output step to a source step with the
   same Some/None shape. It cannot equate the result with a pure
   mathematical function of the item without stronger mapper evidence.
   A predicate may mutate state. No generic proof may assume that a
   future invocation on the same item gives the same answer.
5. Verify the default bodies once with abstract types. Compare ordinary
   dictionary execution against specialization and a handwritten loop.
   Check pull and drop traces before optimizing. Inlining and eliminating
   temporary records must preserve call count, argument order, first
   failure and cleanup. No fusion rule is required for correctness.

### Observable behavior to test in the build

Use a source and callback that record pull, call and drop events. These
are proposed trace assertions, separate from the typing cases below.

| Scenario | Required observation |
|---|---|
| `map(f).take(0).checked_count()` | No source pull or invocation. Drop both owned inputs once. |
| `filter(p).take(1)` with two misses then a hit | Test three items, release both rejected items, skip a fourth pull. |
| `zip` with a nonempty left and empty right | One pull per side on the first step. Release the unmatched left item. |
| Left yields None then Some in `chain` | Only the right is polled after the first None. |
| `any` with a hit before an infinite tail | Return immediately without observing the tail. |
| `checked_sum` of 200, 201, 0 as u8 | Return None before requesting the third item. |
| `find` with a scoped reference item | The matched handle retains its key. A copied scalar can leave the scope. |

## Rules

| Rule | Examples |
|---|---|
| `std.iter.into` | `litmus-packages/iterator-combinators/conversion.accept.json`, `litmus-packages/iterator-combinators/conversion.reject.json` |
| `std.iter.adapter` | `litmus-packages/iterator-combinators/zip.accept.json`, `litmus-packages/iterator-combinators/chain.accept.json`, `litmus-packages/iterator-combinators/mixed-chain.reject.json`, `litmus-packages/iterator-combinators/filter-map.accept.json` |
| `std.iter.callback` | `litmus-packages/iterator-combinators/simple.accept.json`, `litmus-packages/iterator-combinators/owned.accept.json`, `litmus-packages/iterator-combinators/borrowed.reject.json`, `litmus-packages/iterator-combinators/predicate.accept.json`, `litmus-packages/iterator-combinators/wrong-test.reject.json` |
| `std.iter.needs` | `litmus-packages/iterator-combinators/pass.accept.json`, `litmus-packages/iterator-combinators/zip-pass.accept.json`, `litmus-packages/iterator-combinators/missing.reject.json`, `litmus-packages/iterator-combinators/zip-missing.reject.json`, `litmus-packages/iterator-combinators/lazy.accept.json`, `litmus-packages/iterator-combinators/scoped.accept.json` |
| `std.iter.consume` | `litmus-packages/iterator-combinators/update.accept.json`, `litmus-packages/iterator-combinators/fold.accept.json`, `litmus-packages/iterator-combinators/wrong-fold.reject.json`, `litmus-packages/iterator-combinators/empty.accept.json` |
| `std.iter.sum` | `litmus-packages/iterator-combinators/sum-authority.accept.json`, `litmus-packages/iterator-combinators/sum-no-authority.reject.json`, `litmus-packages/iterator-combinators/count-authority.accept.json`, `litmus-packages/iterator-combinators/count-no-authority.reject.json`, `litmus-packages/iterator-combinators/checked.accept.json`, `litmus-packages/iterator-combinators/nonnumeric.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Default methods extend `gen.std.iter`. Review downstream name collisions and the weaker associated bound. `SumItem` is unrelated to `std::logical::Sum`. |
| Contracts, logic and proofs | RFC 0041 laws apply to each adapter. An override is checked against its declared contract. Clients cannot infer default-body facts from the method name. |
| Ownership and permissions | Immediate loans end with the call. Stored owned handles retain scope keys. Existing shared permission tuples suffice once pair evidence is supplied. |
| Erasure and runtime behavior | Finite records and ordinary loops. Preserve runtime Fungible inputs and callback effects. |
| Modules, compilation and caching | Export from `std::iter`. Replace Consume with IntoIterator in the prelude. Record normal default method, associated type and implementation dependencies. |
| C interoperability | No new extern layout or callback ABI. |
| Diagnostics | Point to the borrowed capture stored in an adapter, the missing permission or the mismatched item type. Suggest an immediate method or a checked reduction where applicable. |
| Trust model and Lean model | Reuse ordinary generic calls, matches, holds and loops. No trusted combinator primitive. |

## Alternatives

An eager map needs storage and changes callback order. A uniform stored
callback makes simple updates through `[&mut n]` impossible in `for_each`.
A result-selected sum may need an expected type or explicit type argument.
Requiring a proof for every prefix would block generic inputs lacking a
sequence contract. A silent wrapping default obscures overflow. The build uses `Gather` for collection destinations and a wrapping
`usize` index for enumeration.

## Prior art

[Rust Iterator](https://doc.rust-lang.org/std/iter/trait.Iterator.html)
uses lazy by-value adapters and single-pass consumers. This proposal makes
permission composition explicit and supports separate accumulator types.

## Unresolved questions

The [decision issue](../../issues/iterator-combinators.md) records API,
overflow and verification choices. Keep the proposed chapter and the wider build API distinct until
the additional signatures have been reviewed. Exercise empty, singleton, resumed, truncated and
infinite sources with bounded consumers, plus zero-call cleanup and
overflow on both target widths. Compare both build profiles and the
Lean execution model before claiming conformance.
