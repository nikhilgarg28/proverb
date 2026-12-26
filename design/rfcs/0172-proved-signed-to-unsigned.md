# RFC 0172: Proved signed-to-unsigned casts expose their value

- **Status:** accepted
- **Issue:** issues/signed-cast-result.md
- **Supersedes:** none

## Summary

Make the value guarantee of RFC 0003 available in proofs across the
signed-to-unsigned boundary. The owner approved this change following
PR #902. The compiler and model changes follow separately.

## Motivation

A function converting a nonnegative i32 to a byte after checking its
upper bound should be able to promise that the byte denotes the input.
Previously the checker forgot the value after checking both bounds.

## Design

For a signed input x, the model of `x as u8` is `to_nat(x)`. It is defined
using the very proof of nonnegativity the cast requires. For example,
255i32 converts to 255u8. Neither 256i32 nor -1i32 fits. The latter
still fails even for u128.

At equal or greater width, use the upper bound on the signed snapshot's
magnitude. At smaller width, use the supplied strict upper bound instead.
Chapter 13 specifies the result for both cases.

## Rules

| Rule | Examples |
|---|---|
| `core.check.prim` | `litmus/ops-int/signed-value.accept.prvb`, `litmus/ops-int/signed-value.reject.prvb` |

## Interactions

The source types, interfaces, proof obligations, ownership, permissions,
erasure, runtime representation and C ABI stay unchanged. Clients may
rely on the equation in contracts. Recheck affected proofs when the
compiler changes. Existing diagnostics for missing fit proofs still
apply. The Lean model and Rust checker must agree on the snapshot and
its range proof. No new axiom is needed.

## Alternatives

A fresh result hides the value. A low-bits equation like truncation's
forces callers to recover the mathematical value despite proving fit.

## Prior art

RFC 0003 requires exact conversions. RFC 0078 likewise exposes the value
of a character cast in a primitive's snapshot.

## Unresolved questions

None. Verify the Lean lemmas, compare the two checkers and exercise
narrowing, equal-width and widening casts in the conversion library.
