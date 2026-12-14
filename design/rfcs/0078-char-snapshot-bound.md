# RFC 0078: A char's snapshot carries its bound

- **Status:** draft
- **Issue:** issues/char-snapshot-bound.md
- **Supersedes:** none

## Summary

Core represents a `char`'s snapshot as a bare `Nat`, which loses the fact
that every `char` is at most `0x10FFFF`. This RFC makes the snapshot that
`Nat` together with a proof of that bound, the way an integer's snapshot
carries its range. With the bound in hand, a conversion `c as T` from
`char` to an integer type that holds every scalar value gives exactly `c`'s
scalar value, and proofs can use that value.

The owner deferred the representation choice (2026-12-13 23:45Z, card in
the thread "Port erasure and codegen to new Core"). The option taken was
the bound in the snapshot. Accepting this RFC confirms that choice and
authorizes the build. Nothing here has run yet. The admission of char
conversions without a value (PR #247) is built separately and is
authorized by `text.char` alone.

## Motivation

`text.char` says `c as u32` always succeeds and that a `char`'s model is
its scalar value. A program should then be able to rely on the result:

```
fn code(c: char) -> (r: u32)
    gives(@(r <= 1114111))
{
    c as u32
}
```

Core cannot prove this today. The value of `c as u32` would have to be a
`u32` snapshot, which needs a proof that `c`'s `Nat` fits 32 bits, and the
bare `Nat` carries no such fact. The only honest values left are `n mod
2^32` (true, but a proof can't simplify it back to `n`) or no value at
all (what PR #247 builds as a first step).

## Design

**Snapshot.** The snapshot of `char` is `PSigma Nat (fun n => n <= 1114111)`,
the scalar value and the proof that it is at most `0x10FFFF`. A char
constant's snapshot is its scalar with a decided proof, as an integer
constant's is. The model of a `char` stays its scalar value, the
snapshot's first part.

**Comparison.** A comparison of two `char`s compares the first parts, as
it compares the values today.

**Conversion.** A conversion from `char` to an integer type whose range
holds every scalar value (`u32` and wider, `i32` and wider) is wrapping
only and never fails. Its result is the snapshot of the same value, `n`
unsigned or `Int.ofNat n` signed, and its fit follows from the char's
bound decided against the target's, as for a widening integer conversion.
No other conversion takes a `char` source.

**Not changed.** The surface (`text.char`) is unchanged: `c as u32` is the
only char conversion the typer accepts. Layout and erasure are unchanged:
a `char` is four bytes and its run-time value is its scalar.

## Rules

| Rule | Examples |
|---|---|
| `types.logical.snapshot` | `litmus/text-char/as-u32-below-the-bound.accept.prvb`, `litmus/text-char/as-u32-not-below-the-plane.reject.prvb` |
| `core.syntax.types` | `litmus/text-char/as-u32-below-the-bound.accept.prvb`, `litmus/text-char/as-u32-not-below-the-plane.reject.prvb` |
| `core.check.prim` | `litmus/text-char/as-u32-of-a-constant.accept.prvb`, `litmus/text-char/as-u32-below-the-bound.accept.prvb`, `litmus/text-char/as-u32-not-below-the-plane.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None at the surface. |
| Contracts, logic and proofs | A proof can use `c as u32`'s value and `c`'s bound. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: the bound is a proof and is erased. |
| Modules, compilation and caching | Stored libraries are rebuilt (the snapshot of `char` changes shape). |
| C interoperability | None. |
| Diagnostics | None new. |
| Trust model and Lean model | Lean first: `Kernel.shapeOfTy`, char constants, comparison and `primValue` for the char conversion, then the Rust mirror. No new prelude lemma: the fit is `Nat.le_trans` at decided bounds. |

## Alternatives

- **Keep the bare `Nat`, value `n mod 2^32`.** No representation change,
  but proofs can't simplify the result to `n` without the bound, which is
  the fact they lack.
- **Keep the bare `Nat`, no value** (PR #247 today). Sound but weak: the
  result is just some `u32`.
- **Carry full scalar validity** (at most `0x10FFFF` and not a surrogate).
  Faithful to `text.char`, but no Core operation needs the surrogate gap,
  and every char constant would carry a larger proof. It can be added
  later with `char::from` (issue C1).

## Prior art

Lean 4's `Char` is a structure of a `UInt32` and a proof that it is a
valid scalar value. Rust's `char` has the same invariant, checked by
`char::from_u32`.

## Unresolved questions

C1 and C2 in [the issue](../../issues/char-snapshot-bound.md). Neither
blocks acceptance; both have recommendations.

Build sequence: Lean (`shapeOfTy`, constants, comparison, `primValue`,
KernelLitmus cases), corpus re-export, Rust Core mirror, then the three
examples above as tests.
