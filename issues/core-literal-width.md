# The core gives every integer literal the type `int(32)`

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C15 decision in the core-semantics review on 2026-12-01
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

## Decision

Each runtime integer literal in the core carries its resolved integer
type, including width and signedness, together with its value. Elaboration
writes that type after surface type checking; the core does not infer it
from context or require conversions from a fixed `u32` literal type.
Source suffixes remain optional where the surface rules can determine the
type. This extends option 1 to the full integer type already described by
the specification, rather than preserving the model's unsigned-only
representation as the language's limit.

Once the source type checker has resolved the literal's type, it checks
representability and reports an out-of-range source error there. The core
independently validates both the declared type and the value's range. A
source error should not first emerge as a core-checker failure; rejection
of incorrectly elaborated core is a compiler defect, while malformed
direct core input is rejected at the core boundary. Neither stage silently
truncates or wraps an out-of-range literal.

For example, the `2` in `n * 2` with `n: u64` becomes a `u64` core
literal, and `5_000_000_000u64` can be represented directly. The value
`255` as `u8` is valid and `256` as `u8` is rejected. The annotation adds
no runtime conversion, boxing or bookkeeping; lowering emits the typed
constant. This decision does not by itself implement other integer
operations in the currently limited model and backend.

Reconcile the representations, range checks, diagnostics, serialization
and supported lowering through
[core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, elaborating contracts

Found while widening elaboration to the other unsigned integers: every
program with a literal of another width was rejected by the core checker.
The widening was taken back out; elaboration covers `u32` until this is
decided. The change is in the core and the Lean model, below elaboration.

### 2026-12-01, owner, core-semantics review (C15)

The owner accepted explicitly typed core literals (option A) and asked
that out-of-range values be diagnosed when their source types are
resolved. Record source checking first with independent core validation
as a backstop. Imported this issue from `origin/elab-contracts` preserving
its original question, options and log. Only decision recording and the
section commit amendment happen now; implementation remains deferred.
