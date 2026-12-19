# RFC 0078: A char's snapshot carries its bound

- **Status:** proposed
- **Issue:** issues/char-snapshot-bound.md
- **Supersedes:** none

## Summary

Core represents a `char`'s snapshot as a bare `Nat`, which loses the fact
that every `char` is at most `0x10FFFF`. This RFC makes the snapshot that
`Nat` together with a proof of that bound, the way an integer's snapshot
carries its range. With the bound, a conversion `c as T` from `char` to an
integer type that holds every scalar value gives exactly `c`'s scalar
value, and a contract can say so. A `char`'s model stays its scalar value,
a `Nat`, and is now stated in `types.logical.model`.

The owner deferred the representation choice on 2026-12-13 at 23:45Z
(card in the thread "Port erasure and codegen to new Core"), and the
option taken was the bound in the snapshot. Accepting this RFC confirms
that choice and authorizes the build. Nothing here has run yet.

## Motivation

`text.char` says `c as u32` always succeeds and that a `char`'s model is
its scalar value. A program should then be able to rely on the result:

```
fn code(c: char) -> (r: u32)
    gives(@(r === c))
{
    c as u32
}
```

Core cannot give that value today. The result is a `u32` snapshot, which
needs a proof that the value fits 32 bits, and a bare `Nat` carries no
such fact. The only honest values left are `n mod 2^32` (true, but no
proof can simplify it back to `n`) or no value at all. PR #247 builds the
second as a first step.

## Design

**Snapshot.** The snapshot of `char` is `PSigma Nat char.fits`, where the
prelude defines `char.fits n := n <= 1114111` (`0x10FFFF`). This mirrors
the named `u32.fits` that integer snapshots use, so a proof never restates
the predicate at each projection. A char constant's snapshot is its scalar
with a decided proof, as an integer constant's is. The snapshot type also
holds the surrogate values, which no `char` has (C1).

**Model.** A `char`'s model is its scalar value, the snapshot's first
part. That is what `text.char` says. Core now states it explicitly
(`modelOfTy` gets a `char` case) instead of reaching it through the
snapshot, so generic code at `T = char` and std's `PartialEq for char`
still see a `Nat`.

**Comparison.** A comparison of two `char`s applies its decider to their
scalar values, as it does today.

**Conversion.** A conversion from `char` is admitted only to an integer
type whose range holds every scalar value (`u32` and wider, `i32` and
wider). It is wrapping only and never fails. Its result is the snapshot of
the same value, `n` unsigned or `Int.ofNat n` signed. Its fit follows from
the char's bound decided against the target's, by `Nat.le_trans`, as for a
widening integer conversion.

**Not changed.**
- The surface: `c as u32` is the only char conversion the typer accepts.
- Proof search: it does not read snapshot bounds, so `c as u32 <= 0x10FFFF`
  is not found automatically, just as `x <= 255` for `x: u8` is not
  (`types.target.proofs`).
- No logic operations are added on `Snap<char>`.
- Layout and erasure: a `char` is four bytes, and the bound is a proof, so
  it is erased.

**Order.** This RFC depends on PR #247, which admits char conversions
without a value under `text.char`. The `core.check.prim` sentence here
describes both that admission and the value. If this RFC is rejected, a
follow-up states the admission alone.

## Rules

| Rule | Examples |
|---|---|
| `types.logical.snapshot` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb` |
| `types.logical.model` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb` |
| `core.syntax.types` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb` |
| `core.check.prim` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb`, `litmus/text-char/as-u32-is-not-the-next-scalar.reject.prvb` |

`types.logical.snapshot`, `types.logical.model` and `core.syntax.types`
have an accepting example only. They change a representation that a
program observes only through what a conversion gives. The rejecting side
of that boundary, a value other than the scalar, belongs to
`core.check.prim`, and its reject example covers it. A program rejected
because of the snapshot or model rules alone would need logic operations
on `Snap<char>`, and this RFC adds none.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None at the surface; `types.logical.model` now names `char`'s model. |
| Contracts, logic and proofs | A contract can state `c as u32`'s value. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: the bound is a proof and is erased. |
| Modules, compilation and caching | Stored libraries are rebuilt, because the snapshot of `char` changes shape. |
| C interoperability | None. |
| Diagnostics | None new. |
| Trust model and Lean model | Lean first. One new prelude definition, `char.fits`. No new lemma: the fit is `Nat.le_trans` at decided bounds. |

## Alternatives

- **Keep the bare `Nat`, with value `n mod 2^32`.** This needs no
  representation change, but proofs can't simplify the result to `n`
  without the bound, which is exactly the fact they lack.
- **Keep the bare `Nat`, with no value** (PR #247 today). Sound but weak:
  the result is just some `u32`.
- **Carry full scalar validity** (at most `0x10FFFF` and not a surrogate).
  Then `Snap<char>` would be exactly the image of `char`. But no Core
  operation needs the surrogate gap, and every char constant would carry a
  larger proof (C1).

## Prior art

Lean 4's `Char` is a structure of a `UInt32` and a proof that it is a
valid scalar value. Rust's `char` has the same invariant, checked by
`char::from_u32`.

## Unresolved questions

C1 and C2 in [the issue](../../issues/char-snapshot-bound.md). Neither
blocks acceptance, and both have recommendations. Proof search reading
snapshot bounds as facts, for integers and chars alike, is not proposed
here; it would be search's own RFC.

Build sequence:
1. Lean:
   - `char.fits` in the prelude.
   - `shapeOfTy` for `char`.
   - Char constants.
   - Char comparison over first parts.
   - `modelOfTy` gets a `char` case.
   - `primValue` for the char conversion.
   - KernelLitmus cases: values, a wrong value rejected, and `PartialEq` at `char`.
2. Corpus re-export.
3. The Rust Core mirror (`kernel.rs` `shape_of_ty` and constants, `check.rs` comparison and `prim_value`, `model_of_ty`), then the std rebuild.
4. The two examples above as tests.

The legacy checker's own char models (`RuntimeModel.lean`,
`runtime_model.rs`) are out of scope, since that path is being retired.
