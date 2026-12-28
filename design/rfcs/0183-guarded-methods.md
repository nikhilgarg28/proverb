# RFC 0183: Required trait methods with conditions

- **Status:** accepted
- **Issue:** issues/guarded-methods.md
- **Supersedes:** RFC 0173

## Summary

Use existing method-level `where` clauses for mandatory obligations.
Allow omission on a proved impossible domain. This also replaces RFC
0178, preserving its ordinary compiler-checked supertraits in chapter 7.
The [earlier anchor choice](../decisions/whenever-traits.md) and
[explicit companion bounds](../decisions/explicit-whenever-use.md) are
retired. The pre-merge examples of the old grammar are available at
[fb631cfd9](https://github.com/nikhilgarg28/proverb/tree/fb631cfd9/litmus-packages/whenever).
The upgrade and ordinary supertrait decisions continue to apply.

## Motivation

```proverb
trait Borrow<Q: ?Discard + Model>: Model {
    logic fn view(x: ModelOf<Self>) -> ModelOf<Q>;
    logic fn preserves(a: ModelOf<Self>, b: ModelOf<Self>, h: @(a == b))
        -> @(Self::view(a) == Self::view(b)) where Self: Eq, Q: Eq;
}

logic fn forward<Q: Eq, K: Borrow<Q> + Eq>(
    a: ModelOf<K>, b: ModelOf<K>, h: @(a == b)
) -> @(K::view(a) == K::view(b)) {
    <K as Borrow<Q>>::preserves(a, b, h)
}
```

A map can use the law with exactly the bounds needed for comparing
keys and queries. A type may still offer a borrowed view without
offering equality. Keep the converse as an independent obligation.
The two order laws use Ord and trace agreement uses Hash on both
representations. A derivable model bound comes from those same traits.

## Design

[Chapter 183](../../spec/183-guarded-methods.md) gives the conditions and
omission rule. Keep chapter 30's ordinary grammar. Remove the pre-merge
trait header extension and its anchor, provider and visibility rules.
A name spelled `whenever` has no special meaning. No conditional
supertrait, implied trait implementation, negative bound or `uses`
declaration is introduced.

A method may itself require Copy. A call to another method on the
same receiver acquires no Copy guarantee from this fact. In particular,
a conditional clone law can relate the result to the snapshot only
when its own prerequisites are available. This RFC does not change
Clone's signature.

For a missing method, start with the implementation head. For
`impl<T> View<T> for Boxed<T>`, a condition `where Q: Mark` is open
even if no known type implements Mark. A condition requiring
`Boxed<T>: Mark` can instead have a closed empty set of possible
providers under coherence. A header such as `impl<T: Other> Mark for Boxed<T>`
whose prerequisites are unresolved prevents that conclusion. If only `Boxed<u32>` matches,
the author still owes a method. Check it under the conditions of the
declaration. Adding that implementation can break an upgrade.

An implementation may use ordinary checked resolution for fixed goals,
structural class checks and bounded intersection of implementation
headers. Try every inexpensive contradiction before branching. Stop at
an unresolved branch. A useful diagnostic can show a concrete witness,
but the author never needs to supply a witness to request checking.
Search only for missing requirements. Reuse results for identical
conditions within the same environment. Use the ordinary projection
limits and a shared work budget for branching. Never infer absence from a
timeout or from an unfinished proof.

## Rules

| Rule | Examples |
|---|---|
| `gen.trait.contract` | `litmus-packages/guarded-methods/repeat.accept.json`, `litmus-packages/guarded-methods/missing-condition.reject.json`, `litmus-packages/guarded-methods/stronger.reject.json` |
| `gen.trait.condition` | `litmus-packages/guarded-methods/relaxed.accept.json`, `litmus-packages/guarded-methods/law-call.accept.json`, `litmus-packages/guarded-methods/default.accept.json`, `litmus-packages/guarded-methods/law-call.reject.json`, `litmus-packages/guarded-methods/default.reject.json` |
| `gen.trait.laws` | `litmus-packages/guarded-methods/law-call.accept.json`, `litmus-packages/guarded-methods/law-omit.accept.json`, `litmus-packages/guarded-methods/law-call.reject.json`, `litmus-packages/guarded-methods/law-omit.reject.json` |
| `gen.trait.omission` | `litmus-packages/guarded-methods/open-argument.reject.json`, `litmus-packages/guarded-methods/law-omit.accept.json`, `litmus-packages/guarded-methods/copy.accept.json`, `litmus-packages/guarded-methods/generic.accept.json`, `litmus-packages/guarded-methods/law-omit.reject.json`, `litmus-packages/guarded-methods/copy.reject.json`, `litmus-packages/guarded-methods/generic.reject.json` |
| `core.check.impl` | `litmus-packages/guarded-methods/law-omit.accept.json`, `litmus-packages/guarded-methods/copy.accept.json`, `litmus-packages/guarded-methods/generic.accept.json`, `litmus-packages/guarded-methods/law-omit.reject.json`, `litmus-packages/guarded-methods/copy.reject.json`, `litmus-packages/guarded-methods/generic.reject.json` |
| `gen.trait.super` | `litmus-packages/guarded-methods/ordinary.accept.json`, `litmus-packages/guarded-methods/ordinary.reject.json` |
| `core.check.trait` | `litmus-packages/guarded-methods/premise.accept.json`, `litmus-packages/guarded-methods/premise.reject.json` |
| `core.check.evidence` | `litmus-packages/guarded-methods/premise.accept.json`, `litmus-packages/guarded-methods/premise.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Each method retains its own prerequisites. Ordinary supertraits are unchanged. |
| Contracts, logic and proofs | A proof comes from the checked definition applied to the same arguments and dictionaries. Existing cycle checks still apply. Omission introduces no proof term. |
| Ownership and permissions | Only the guarded body gains its class guarantees. A caller must establish Copy before use. |
| Erasure and runtime behavior | No dynamic guard test. Check all prerequisites before erasure and dispatch. |
| Modules, compilation and caching | Recheck declarations against changed providers including negative lookups. No type enumeration at calls. |
| C interoperability | No change to foreign signatures. |
| Diagnostics | Name missing members at implementation headers and missing evidence at calls. |
| Trust model and Lean model | No new trusted rule. Independently check the conditions, absence and supplied arguments in the models that consume them. |

## Alternatives

Separate traits require consumers to request companion evidence. Inferring
that evidence requires searching for providers and controlling proof
cycles. Conditional supertraits also express obligations on other types,
which these methods deliberately leave out. Requiring a body for every
impossible case can leave an author unable to implement a law. Accepting
every currently unresolved guard would admit missing methods for future
types.

## Prior art

[Rust trait methods](https://doc.rust-lang.org/reference/items/traits.html)
can have their own bounds. Rust still requires bodies for required methods
even for some unsatisfiable conditions. Proverb additionally checks
omissions, so authors of proof methods need no fabricated inhabitant of
an impossible case.

## Unresolved questions

The [implementation spelling decision](../../issues/guarded-methods.md)
requires every supplied method to repeat all conditions. No open choices.
Check the source model first, then compare both sides of each example
in the compiler and exercise concrete and generic calls through Core.
The package examples specify verdicts. The build reports executions.
