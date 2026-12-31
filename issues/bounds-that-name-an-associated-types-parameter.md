# Gaps with associated types that have parameters of their own

- **Kind:** task
- **Status:** open
- **Rules:** `gen.assoc`, `types.param.index`

## Question

Two correct programs are refused:

1. A bound that names the type's own parameter, `trait Family { type At<n: Nat>: Ranked<n>; }`. Every implementation gets
   P0225, "needs `Mark<_>: Ranked<_>`": the type checker reads `n` in the bound as an unknown argument. The core
   already puts the value of the parameter into such a bound.
2. A local as the argument, where the type comes from an unknown implementation. With `fn make(n: usize) -> Self::At<{ n }>`
   in the trait, `let k = n; let x = F::make(k);` gives P0200, "the logical indices of this record do not match".
   `F::make(n)` with the function's own parameter works.

## Log

- 2026-12-31: found while testing bounds without such an argument, which work now.
