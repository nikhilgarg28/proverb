# Termination of implementations by their form

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0044; removing the size-change analysis from the type checker and Core
- **Rules:** `core.check.impl.founded`, `core.check.impl.founded.assoc`, `core.check.trait.acyclic`, `gen.derive.impl`

## Scope

The owner adopted a syntactic termination rule for trait resolution on
2026-12-09 for compile time, and asked that it have no built-in
exceptions. [RFC 0044](../design/rfcs/0044-impl-termination.md)
proposes it.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| T1 | When is an impl bound small enough? | (a) receiver smaller, or receiver not larger and whole bound smaller (lexicographic); (b) whole bound smaller (Paterson); (c) bounds on bare parameters only (Haskell 98) | (a): keeps the accepted `wrapper-growing-destination` fixture at no extra cost |
| T2 | May a bound fix an associated type to a new parameter, `I: Source<Item = X>, X: P`? | (a) no: a fixed associated type's parameters must occur in the implementing type; (b) yes, which can loop | (a) |
| T3 | What may an associated type definition name? | (a) associated types of smaller types, not nested (the type-family rule); (b) none | (a): std's and litmus's projections on smaller types stay accepted |
| T4 | How are trait `where` clauses and supertraits kept from looping? | (a) the graph of required traits has no cycle, and each impl meets them where declared; (b) a size condition on each requirement | (a): std's operator traits on `ModelOf<Self>` fit, and no size condition can, since `ModelOf<Self>` is not smaller than `Self` |
| T5 | What bounds does a derived implementation get? | (a) `P: Tr` for each type parameter a field mentions, and the `where` clause checked once at the derive; (b) every type parameter (Rust); (c) inferred by solving the shape goal (GHC) | (a) |

## Log

### 2026-12-09, RFC 0044

The owner chose the syntactic rule over the size-change analysis, for
compile time, with no built-in exceptions for `ModelOf` or derive. The
RFC was written as a draft.
