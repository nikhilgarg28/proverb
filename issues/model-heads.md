# Implementations for the structural model of a type

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0072; the standard library's order on the models of `Option<T>` and `Result<T, E>`
- **Rules:** `core.check.impl.founded`, `gen.impl.coherence`, `mod.coherence.orphan`

## Scope

[RFC 0072](../design/rfcs/0072-model-heads.md) allows
`impl<T: PartialOrd> PartialOrder for ModelOf<Option<T>>`: a trait
implemented for the structural model of a struct or enum.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| M1 | May an implementation's head be the structural model of a type, `ModelOf<S<P..>>`? | (a) yes, keyed by `S`; (b) no: the library orders the type, not its model | (a), agreed |
| M2 | What of `ModelOf<S>` when `S` has a written `impl Model`? | (a) an error: implement the trait for the written model type; (b) the head names that model type | (a) |
| M3 | Must the head's arguments be distinct type parameters? | (a) yes: `ModelOf<Pair<T, T>>` and `ModelOf<Wrap<u8>>` are errors; (b) any arguments, matched as for other heads | (a), agreed |
| M4 | When is a model head local for the orphan rule? | (a) exactly when `S` is; (b) never: only the trait's crate may write one | (a) |

## Log

- 2026-12-13 03:58: owner agreed, in agent 5's thread, to implementations on structural models with a head keyed by `S` and distinct parameters, an exception to the rule that a head names no associated type (M1, M3). RFC 0072 drafted.
