# Termination of implementations by their form

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0044 on 2026-12-09, recorded on PR #158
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
| T1 | When is an impl bound, or a projection in an associated type, small enough? | (a) its goal is below the head: receiver smaller, or receiver not larger and whole goal smaller (lexicographic), one relation for both; (b) whole goal smaller (Paterson); (c) bounds on bare parameters only (Haskell 98) | (a): keeps the accepted `wrapper-growing-destination` fixture, and one relation for bounds and definitions closes the loop the review found |
| T2 | May a bound fix an associated type to a new parameter, `I: Source<Item = X>, X: P`? | (a) no: a fixed associated type's parameters must occur in the implementing type; (b) yes, which can loop | (a) |
| T3 | What may an associated type definition name? | (a) associated types of smaller types, not nested (the type-family rule); (b) none | (a): std's and litmus's projections on smaller types stay accepted |
| T4 | How are trait `where` clauses and supertraits kept from looping? | (a) the graph of required traits has no cycle, and each impl meets them where declared; (b) a size condition on each requirement | (a): std's operator traits on `ModelOf<Self>` fit, and no size condition can, since `ModelOf<Self>` is not smaller than `Self` |
| T5 | What bounds does a derived implementation get? | (a) `P: Tr` for each type parameter a field mentions, and the `where` clause checked once at the derive; (b) every type parameter (Rust); (c) inferred by solving the shape goal (GHC) | (a) |
| T6 | What is the structural model of a struct, tuple or enum `S<P..>`? | (a) the logical type of its field models, indexed by `S`'s own parameters `P..`; (b) `S` over the arguments' models, `S<ModelOf<P>..>`, as built today | (a): (b) fails for a field like `Option<I::Item>`, and naming it through its fields breaks rule 2 for recursive types |
| T7 | What bounds does `#[model(derive(PartialEquiv))]` put on the parameters? | (a) the runtime trait that requires the relation, `P: PartialEq`; (b) none, checked per use | (a) |

## Log

### 2026-12-09, RFC 0044

The owner chose the syntactic rule over the size-change analysis, for
compile time, with no built-in exceptions for `ModelOf` or derive. The
RFC was written as a draft.

### 2026-12-09, acceptance

The owner accepted RFC 0044 with every recommended option, T1 (a) to
T7 (a). The size-change analysis and the per-call termination checks
go; implementations, associated type definitions, required traits and
derives are checked by their form alone, with no built-in exceptions.
