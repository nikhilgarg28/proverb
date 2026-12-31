# How should Core build and consume owned arrays of partial values?

- **Kind:** decision
- **Status:** open
- **Blocks:** repeated calls at a const parameter length and cleanup of materialized arrays of non-Discard partial values
- **Rules:** `partial.slot.repeat`, `partial.drop`, `mem.inline.forget`, `core.syntax.statements`, `core.check.move`, `core.ctx.drop`

## Question

Which checked operations should represent these two parts of RFC 0216?
The source results are decided. A call of `T::uninit()` runs once per
element, even when its result is Copy. An owned array can end given a
fact for every element. The missing choice is what Core accepts.

```proverb-loose
use std::partial::{Partible, Partial, Slot};

fn build<T: Partible, const N: usize>() -> [Partial<T>; N] {
    [T::uninit(); N]
}

fn end<T: ?Discard, const N: usize>(a: [Slot<T>; N])
    needs(@(forall |i: Nat| i < N ==> a[i] === Slot::Uninit))
{}
```

The chapter 13 array literal has a known number of operands. A repeat
takes **one operand**, evaluated before the repeat. Even for Copy, one
call is wrong at zero and in general at lengths greater than one. RFC
0222 covers fieldless constructors. It cannot evaluate a call per index.

A move from an element is forbidden. Replacing an element could extract
a payload, but leaves an array to consume. Whole-value drop has no
argument for the all-elements proof. The source operation
`mem.inline.forget` has no corresponding rule in this Core. For an
array with destructors the checker must also establish which code runs
at each index. An erased disjunction cannot tell an untagged union which
destructor to run.

## Options

1. Add checked array construction and consumption forms. Check an element
   body once with a bounded index and, on consumption, the element and
   its fact. Transfer ownership exactly once per index. Allow empty
   construction and cleanup to erase when the bodies do nothing.
   This extends Core and needs a model and a trust review.
2. Specify narrower primitives for these two operations. A builder calls
   an eligible zero-argument initializer N times, and a forget operation
   consumes recursively empty arrays given the uniform proof. Nonempty
   arrays would still need a checked loop to replace and drop each live
   element, and a proof that the result is empty. This needs authority for
   the primitives and an account of handwritten partial types without an
   empty replacement.
3. Keep the current Core. At a literal length elaboration can write each
   call separately and keep elements separate when the array has no
   other use. That cannot implement the two signatures above. This
   leaves accepted programs unsupported and costs grow with the length.

The [RFC 0216 decision](../design/decisions/rfc-0216-accepted.md)
authorizes `slot_image` for conversion. It does not authorize either
primitive. None of the options changes the [slot and grant
representation](../design/decisions/slot-union-and-grant.md). Adding a
run-time tag or silently treating a union with a destructor as plain
would conflict with those requirements.

## Log

### 2026-12-31, after #1132

Raised while implementing the two operations separately from #994.
See also [fieldless repeats](empty-slot-repeat-core.md) and
[array checking](partial-array-checking.md).
