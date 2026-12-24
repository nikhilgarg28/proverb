# How does a borrowed pattern binding name its place?

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision 9 on 2026-12-15 for PR #242
- **Blocks:** source parity for borrowed patterns and borrowed guards
- **Rules:** `ops.pat.modes`, `values.match.modes`, `values.alias.meaning`, `ops.deref`

## Question

Should a borrowed pattern binding use the same place syntax as an argument
or local alias? Chapter 31 accepts `[x, ..] => *x` for a slice of `u32`.
Chapter 3 gives aliases the rules of borrowed arguments. Chapter 6 defines
`*r` through `Deref`. A borrowed argument `x: &u32` names the place with
`x`, and `u32` has no such dereference.

I recommend the same place syntax everywhere. This would change the
chapter 31 example and the affected decided inputs after an owner decision.
Alternatively, retain explicit dereference for pattern bindings and specify
how it composes with a payload that implements `Deref`. Treating the first
star as optional would make `*x` ambiguous for those payloads.

## Log

### 2026-12-14, PR #242

At 3add4ef8b the Chapter 13 loose checker reports P0206 at the star in
`match-forms/{reference-mode,linear-borrowed,slice-ends}` and
`logical-matches/runtime-bool` from `litmus-packages`. In separate probes
without the stars, the guard passes, the two slice cases reach unsupported
slice matching and the linear struct reaches an ownership error. The
spelling decision alone cannot resolve those lowering failures. No decided
input changed.

### 2026-12-15, PR #242, owner review of the migration

Use ordinary place syntax. Reserve the star for actual dereference.
Slice lowering and ownership remain separate implementation work.
See [decision 9](m1-owner-decisions.md).
