# The core gives every integer literal the type `int(32)`

- **Kind:** decision
- **Status:** open
- **Blocks:** elaborating any integer type but `u32`
- **Rules:** `core.check.prim`

## Question

A constant operand `c` of the core (`o ::= copy p | move p | c`) that is a
number is given the type `int(32)`, in the Lean model
(`lean/Proverb/Check.lean`, `| .nat n => pure (.nat n, .int 32, s)`) and in
both of the compiler's checkers. The core has `int(w)` for any width, but
a program over `u8` or `u64` cannot write a number: `n * 2` with `n: u64`
is rejected, `mul: operands differ in type`. So elaboration covers `u32`
and no other integer type.

How should the core type a number?

## Options

1. **The constant carries its width**, `nat(n, w)`, written by elaboration,
   which knows the type from type checking. The checker stays
   syntax-directed. Serialized programs change shape.
2. **The constant takes the type its place expects**: the parameter it is
   passed to, the place it is assigned to, the other operand of a
   primitive. The core checker then infers, which it does nowhere else.
3. **A conversion primitive**, `int32_to(w)`, that elaboration puts around
   each constant. No change to constants, one more checked primitive, and
   a literal that does not fit 32 bits still cannot be written.

Recommended: 1.

Signed integers are a further question: the core's `int(w)` is unsigned,
with checked arithmetic that aborts below zero.

## Log

### 2026-11-30, elaborating contracts

Found while widening elaboration to the other unsigned integers: every
program with a literal of another width was rejected by the core checker.
The widening was taken back out; elaboration covers `u32` until this is
decided. The change is in the core and the Lean model, below elaboration.
