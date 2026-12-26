# Implementations for the structural model of a type

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25, accepting RFC 0072 ([traits-on-structural-models](../design/decisions/traits-on-structural-models.md))
- **Blocks:** the build of RFC 0072; logical traits of a user's own on the models of structs and enums
- **Rules:** `core.check.impl.founded`, `gen.impl.coherence`, `mod.coherence.orphan`

## Scope

[RFC 0072](../design/rfcs/0072-model-heads.md) allows
`impl<T: Ordered> Before for ModelOf<Maybe<T>>`: a trait implemented for
the structural model of a struct or enum. The compiler already allows it,
for `PartialEquiv`, `Equiv`, `ExactEquiv`, `DecidableEq` and `TotalOrder`
alone, which it knows by name.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| M1 | May an implementation be for the structural model of a type, `ModelOf<S<..>>`? | (a) yes; (b) no | (a), agreed 2026-12-13 |
| M2 | What of `ModelOf<S>` when `S` has a written `impl Model`? | (a) an error: implement the trait for the written model type; (b) it names that model type | (a), as built for the listed traits |
| M3 | Which type arguments may `S` have? | (a) distinct type parameters only: `ModelOf<Pair<T, T>>` and `ModelOf<Wrap<u8>>` are errors; (b) any that a head may name, matched as for `S` itself | (b). The owner agreed to (a) on 2026-12-13. Since then the compiler was built with (b) for the listed traits, and `impl PartialEq for Wrap<u8>` can need it, because `PartialEq` requires `PartialEquiv` of the same type's model |
| M4 | When is such an implementation local for the orphan rule? | (a) exactly when `S` is; (b) never: only the trait's crate may write one | (a), as built for the listed traits |
| M5 | May such a model also be a trait argument of a head? | (a) yes, by the same rule; (b) no, only the receiver | (a): `Sum<Rhs = Self>` and the other operator traits of logical code cannot be implemented for a model otherwise |
| M6 | May two structs whose models are one type, as `Wrap<usize>` and `Wrap<u64>` on a 64-bit target, both have an implementation? | (a) yes: the head as written selects; (b) no: they overlap, on that target | (a). It does not depend on the target, and the listed traits work so already |

## Log

- 2026-12-13 03:58Z: owner agreed, in agent 5's thread, to implementations on structural models with a head keyed by `S` and distinct parameters, an exception to the rule that a head names no associated type (M1, M3). RFC 0072 drafted.
- 2026-12-17: ce17d490b built it for the equivalence traits, matched by name in the compiler, with any type arguments (M3 b).
- 2026-12-24: RFC brought up to date with that. M3 is asked again, and M5 is new: a trial of the general rule showed that `Sum` could not be implemented for a model without it.
- 2026-12-25 22:57Z: owner accepted RFC 0072, with every choice as recommended: any type arguments (M3 b), and trait arguments too (M5 a).
- 2026-12-26: a fresh review of the text found no false proof. It asked M6, and the RFC now states what happens with unions, logical structs and generic models.
- 2026-12-26 02:49Z: owner chose M6 (a): the implementation goes by the type as written.
