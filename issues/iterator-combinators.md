# Which iterator combinators should std provide first?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0093 and the first std adapter implementations
- **Rules:** `std.iter.into`, `std.iter.adapter`, `std.iter.callback`, `std.iter.needs`, `std.iter.consume`, `std.iter.sum`

## Question

Review [RFC 0093](../design/rfcs/0093-iterator-combinators.md) as a
library proposal. The following recommendations remain open.

| Choice | Recommendation | Other option and consequence |
|---|---|---|
| Identity conversion | Keep independent traits and explicit identity implementations for std ranges and adapters. | Option A makes the conversion available generically but needs two compiler fixes, migration of existing implementations and a separate identity guarantee before changing loop lowering. |
| API footprint | Use six adapters and nine consumers as defaults on Iterator. Ship checked reductions and Map first. | An extension trait adds an import but isolates method collisions. |
| Callback ownership | Store Mapper and Predicate values. Use immediate closure types for consumers. | Storing every callback excludes ordinary caller-place updates in consumers. |
| Shared requirements | Relax Needs to ?Discard + Fungible and supply recursive pair evidence. | Keeping implicit Discard excludes linear Alive tokens. Audit any existing reliance on that bound. |
| Arithmetic | Sum in the item type. Require Abort for sum and count. Supply checked alternatives. | An Option-only API avoids extra authority but changes the common result type. A proven sum needs a prefix-bound contract. |
| Exhaustion | Specify pull order, spend a take unit per attempted pull and switch chain sides permanently on left None. | Fusing every adapter adds state and changes behavior after a resumable None. |
| Verification | Start with state preservation and ordinary method contracts. | Stronger user-visible value theorems need additional callback laws and a sequence model. |

## Log

### 2026-12-20, iterator discussion

The owner requested a third RFC covering the standard library surface
and implementation notes. RFC 0093 uses the existing range protocol
(D30) and retains proved arithmetic and explicit abort authority (D6).
It depends on RFC 0091 for closure literals. Receiver lending from
RFC 0092 is optional. No implicit capture conversion or general scope
entry syntax is requested.

### 2026-12-20, by-value conversion

The owner chose IntoIterator as the canonical name. RFC 0093 records
the generic adapter and projected output failures, the default method
and blanket implementation probes, and a possible opt-in generation
mechanism. The supertrait change remains open.

### 2026-12-20, implementing a stored mapper

The draft implementation uses the named-parameter pattern in RFC 0044,
rule 1. An implementation bound containing `I::Item` can hide an
arbitrarily large type. Introducing `A` only in the bounds leaves the
same problem. Put it in the implemented type as well.

```proverb
impl<A, I: Iterator<Item = A>, F: Mapper<A>> Iterator for Map<I, F, A> {
    type Item = A;
    // ...
}
```

The source and mapper are the only fields. The source fixes A for callers.
Both trait obligations have smaller receivers than the implementation
head. No change to termination checking or iterator-specific rule is
needed. The same pattern works for other source and callback traits.

For now the entry point is an inherent method on `Iter<I, A>`, with a
second inherent method for chaining on `Map<I, F, A>`. A default method
with `F: Mapper<Self::Item>` reached P0907 during Core checking in the
prototype. Investigate generic bound elaboration before moving these
methods to Iterator. The runnable subset takes a same-type mapper.
Type-changing adapters still need a way to infer their output.

### 2026-12-20, expanding the std prototype

PR #348 splits the manifest API and implementation. The source fixes A and
the callback fixes B in `Map<I, F, A, B>` through
`I: Iterator<Item = A>` and `F: Mapper<A, Output = B>`. Returning an
Iter wrapper at each step avoids duplicating method definitions. The
[compatibility notes](../std/iter/README.md) track the remaining differences
with Rust. In particular, the generic default-method elaboration problem,
pairing permissions from independent sources and borrowed callback storage
remain open. The additional methods are experimental.

### 2026-12-20, generic method bounds

The P0907 failure above reproduced with an unrelated Source trait and
`F: Op<Self::Value>`. Core now substitutes the enclosing trait arguments
in method bounds and normalizes projected arguments before looking for
evidence. Erasure resolves the same arguments in the caller's scope.
The [generic tests](../examples/iterators/tests/std_chain.prvb) exercise
both a named `F: Mapper<I::Item>` and a closure on a generic source.

This leaves the structural termination rule for implementation heads
unchanged (P0236). Map still names A and B separately. The default sum
uses `S: SumItem<Self::Item>` because the compiler cannot yet represent
`where Self::Item: SumItem` on that method (P0300). This lets the caller
select a distinct accumulator through the result type. The Iter wrapper
keeps its same-type shortcut.

Iterator now exposes 34 of Rust's 61 stable method names directly. See
[the compatibility table](../std/iter/README.md) for the boundaries of
the other 27 and the remaining behavioral differences.

### 2026-12-20, projected where bounds and constrained defaults

The compiler now lowers direct associated-type requirements on runtime
functions to ordinary type parameters with associated bindings. One
parameter carries all requirements on a projection. Calls infer the
argument from the source, including tuple components for unzip and
reference types for copied and cloned. Core checks the equality and
the bounds. No iterator names participate in this transformation.

All 61 stable names are declared directly on Iterator. The inventory
checks the trait's own method list. The [default method tests](../examples/iterators/tests/defaults.prvb)
and [generic source tests](../examples/iterators/tests/sources.prvb)
exercise the additional methods independently of inherent lookup.

Constrained default bodies use static calls. Supporting overrides would
require carrying method-only assumptions through member dispatch.
Required members with these constraints, nested or indexed receivers of
where predicates, and projections already fixed by an equality remain
outside this lowering. The structural restriction on implementation
heads is unchanged. See [the compatibility table](../std/iter/README.md)
for behavioral differences from Rust.

### 2026-12-20, dispatch and nested projections

Constrained defaults with owned results participate in member dispatch.
A method can require `Self::Part: Boxed` and
`<Self::Part as Boxed>::Value: Ord` in either order. Lowering visits the
owner first and reuses one parameter per projection. Core checks the
receiver equalities at the call, including when an override supplies
the body. The override can spell the result as a concrete type. The
member table adapts the implementation's arguments and result to the
generic caller's representation.

A generic function can still use other methods on a receiver missing
an extra trait. For example, an iterator can provide `next` without
implementing `ExactSize`. The table keeps its slot layout and uses an
unreachable abort stub for a closed receiver requirement that has no
implementation. Core rejects such calls before code generation.

[Countdown](../examples/iterators/tests/countdown.prvb) overrides
`Iterator::max` in constant time. The same dispatch works for traits
outside std. Constrained accessors such as `by_ref` still use static
calls because the member table cannot return places. Required methods
with method-only receiver bounds, indexed projections and projections
already fixed by an equality remain outside this lowering. The
structural restriction on implementation heads is unchanged. See
[the compatibility table](../std/iter/README.md) for differences from Rust.
