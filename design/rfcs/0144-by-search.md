# RFC 0144: `by search`

- **Status:** accepted
- **Issue:** issues/by-search.md
- **Supersedes:** none

## Summary

`search` joins `check`, `compute` and `linear` as a strategy that the prelude
names. `prove!(P) by search` runs the step `search` of RFC 0101 with no names,
so it stands for `prove!(P) by |g: Goal| g.search(names!())`.

## Motivation

`search` is the strategy that std asks for most. On 2026-12-25, 139 of its 758
strategies were exactly this:

```proverb-loose
prove!(_) by |g: Goal| g.search(names!())
```

The closure says nothing that the word `search` does not. Its parameter needs the
type `Goal`, since the type is what marks a strategy, and `names!()` is the empty
list of definitions and lemmas. With this RFC the same proof is:

```proverb-loose
prove!(_) by search
```

## Design

`std::proof` declares a fn beside the three it has:

```proverb-loose
pub logic fn search(g: Goal) -> Option<Proof> {
    g.search(names!())
}
```

It uses the facts in scope, `linear`, and cases, as `logic.strategy.search` says,
and no definition or lemma. A proof that needs some still names them, in the form
with the closure. So what a proof depends on is written at the proof, as before.

The prelude has the name, so no import is needed. A declaration of the module, a
parameter or a local named `search` comes first, as with every prelude name.

## Rules

| Rule | Examples |
|---|---|
| `logic.prove.strategy` | `litmus-packages/proof-strategies/by-search.accept.json`, `litmus-packages/proof-strategies/by-search-opens-nothing.reject.json` |
| `logic.strategy.steps` | `litmus-packages/proof-strategies/by-search-in-an-operation.accept.json`, `litmus-packages/proof-strategies/by-search-opens-nothing.reject.json` |
| `mod.prelude` | `litmus-packages/proof-strategies/search-of-ones-own.accept.json` |
| `logic.strategy.erase` | `litmus-packages/proof-strategies/proof-is-used-like-any-other.accept.json`, `litmus-packages/proof-strategies/strategy-as-a-proof.reject.json` |

The text of `logic.strategy.erase` does not change. It is listed because the
prelude's amended row stands in the section after it.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One more public fn in `std::proof` |
| Contracts, logic and proofs | A shorter way to write an existing strategy. `_` is unchanged and still never runs `search` |
| Ownership and permissions | None |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | One more prelude name. A program that declares `search` keeps its meaning |
| C interoperability | None |
| Diagnostics | None |
| Trust model and Lean model | None. The kernel checks the proof that is found |

## Alternatives

- **Let `|g|` stand for `|g: Goal|`.** A closure after `by` can also be a proof
  of a `forall`, where `x` in `|x| h(x)` is a value. The proposition would then
  decide which of the two a closure is, so a change to the proposition could
  change what the closure means.
- **Leave out `names!()` in `g.search()`.** A step would then take one argument
  or none, which no fn of the language does.
- **Keep the long form only.** It is noise in the most common case.

## Prior art

Lean's `simp` and `grind` take an optional list in brackets, and are written alone
when there is nothing to add.

## Unresolved questions

None.
