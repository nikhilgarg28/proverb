# A trait implemented for a float, or for a struct that holds one

- **Kind:** task
- **Status:** open
- **Blocks:** any trait of a program implemented for `f32`, `f64` or a type with a float field
- **Rules:** `types.float.opaque`, `core.check.trait`

## Goal

These programs follow the rules, and each stops with P0907, an error of
the compiler's own checker:

```proverb
trait A { fn n(&self) -> u32; }
impl A for f64 { fn n(&self) -> u32 { 1 } }
```

```proverb
trait A { fn n(&self) -> u32; }
struct W { x: f64 }
impl A for W { fn n(&self) -> u32 { 1 } }
```

The message is "the witness of the implementation of A does not have the
trait's interface type" (`core.check.trait`). It is the same for `f32`,
and for a method that takes `self`.

## Cause

The checker states a trait's interface at the receiver's model, or at its
snapshot type where it has no model. A float has neither: `find_shape`
and `find_model` in `compiler/crates/core/src/chapter13/kernel.rs` have
no case for `Ty::Float`, so the type is marked as not represented and no
witness can have it. The Lean kernel, `lean/Proverb/CoreSpec/Kernel.lean`,
has no case either. Elaboration's `snapshot_type`, in
`compiler/crates/elab/src/from_typed/logic.rs`, refuses a float too.

## Required behavior

Both programs check, and a call of the method runs.

The snapshot half of `types.float.model` in
[RFC 0060](../design/rfcs/0060-floats.md) looks sufficient: a float's
snapshot is its bits, of type `Nat32` or `Nat64`. This has not been
tried. It would go in the Lean kernel first, then the compiler's kernel,
then elaboration. The `Ieee` model, float arithmetic and float literals
do not look necessary for these programs.

## Out of scope

A workaround for floats alone in the check of implementations.

## Verification

The two programs as accepted examples, with a call that runs, and the
same for `f32`.

## Log

### 2026-12-25, while building PR 696

Found on main (a94400d21) while testing which methods a call on a
primitive type finds. Not fixed there: the owner asked to leave float
work to those already doing it.
