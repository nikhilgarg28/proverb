# Core admits generic calls whose arguments lack required classes

- **Kind:** soundness
- **Status:** open
- **Blocks:** independent admission of generic Core programs
- **Rules:** `core.check.instance`

## What Core accepts

Rust Core accepts a call to `id<T: Copy>` at a non-copyable pair. It
also accepts a generic caller passing a possibly linear parameter to a
callee whose parameter requires `Discard`. The checker trusts an
instantiation that can change the allowed number of uses of a value.
A source check at supertrait selection prevents one route to this
problem. Serialized Core can bypass that check.

## Reproduce

In a local test beside `compiler/crates/core/tests/program_admission.rs`,
read the `program` in
`litmus-chapter13/generic-runs-a-generic-call-at-a-compound-type-argument.accept.json`.
Keep just the struct `GPair` and the signatures and bodies of `main`,
`nest`, `mk` and `id`. Clear the trait, implementation and enum arrays.
Make each of these changes independently to that reduced program.

1. Set `id`'s first type parameter's `copy` flag to true and change the
   return operand in its body from a move of `x` to a copy of `x`.
   `nest<T>` calls it at `GPair<T>`, which has `copy = false`.
2. Set `nest`'s first type parameter's `maybeLinear` flag to true.
   Its call to `mk<T>` still requires `Discard`.

Deserialize with `read`, append after `c::prelude()`, then call
`c::check::check_program`. Both programs return success. As a control,
leaving the move in the first program reports `core.check.move`.

## Repair

Check classes in the caller's scope at generic instantiation. Audit the
evidence and nominal application paths as well as ordinary calls. Check
the same programs against the Lean Core model and add permanent tests
for positive and negative cases in both checkers.

## Log

### 2026-12-27, review of PR #926
Claude flagged the possibility while investigating an invalid supertrait
implementation. Both independent Rust Core probes above reproduced it on
the Core code of `a0ee53b`. The Lean Core verdict is still to be checked.

### 2026-12-27, overlap with PR #886
[PR #886](https://github.com/nikhilgarg28/proverb/pull/886) already
adds the missing Core class checks alongside `Send`. Verify both probes
against that change before closing this issue. At `52d31d1` its source
supertrait check still passes an unconditional success predicate.
