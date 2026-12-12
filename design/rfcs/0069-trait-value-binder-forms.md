# RFC 0069: Trait value binders with indexed and Copy bounds

- **Status:** proposed
- **Issue:** issues/trait-value-binder-forms.md
- **Supersedes:** none

## Summary

This RFC amends the Core form of trait value types (RFC 0022) in two places
the surface (RFC 0057) already allows and the core cannot yet express:

1. **A bound with a logical argument.** `Any<|S: Within<k>| -> Holder<S>>`,
   where `trait Within<k: Lifetime>`. A Core bound of a binder now carries
   its trait's logical index terms, as a type parameter's bound does. The
   owner chose on 2026-12-12 (decision B1) that the kernel's opaque type of a
   run-time trait value ignores those terms, as the snapshot of a type
   parameter does not depend on its bounds. A logical trait value's type in
   `L` does depend on them, so a permission hidden under `Within<; 1>` is
   not one hidden under `Within<; 2>`.
2. **A binder bounded `Copy`.** `Any<|S: Show + Copy| -> Holder<S>>`. A
   binder records `Copy` beside `?Discard`. A construction needs a `Copy`
   witness for it, and the type opened from it is a `Copy` type parameter.
   Two types that differ only in it are different types.

It changes the text of `core.any.type`, `core.any.construct`,
`core.any.held` and `core.any.kernel`, and no surface rule. The owner also
decided on 2026-12-12 (decision B2) that associated type equalities in a
bound stay out of Core bounds, for type parameters and trait values alike:
the type checker enforces them. The text of `core.any.type` that lists them
is not changed by this RFC.

Both forms are built in the Lean model first and then in the compiler, on
branch `claude/any-bound-indices`. Lean trait value tests pass 46 of 46, the
Rust checker agrees with the model on the 683 exported programs, and the
Lean and Rust erasure agree on 390 programs. A source program opening a
`Copy` trait value runs on C and Cranelift, in dev and release. No source
program with an indexed bound has run: `proverb build` cannot yet compile
any lifetime-indexed trait.

## Motivation

```
trait Within<k: Lifetime> { fn inside(&self) -> u32; }
fn indexed<k: Lifetime>(h: Holder<Num>) -> u32 {
    let x: Any<|S: Within<k>| -> Holder<S>> = Any(h);
    match &x { Any::<S>(b) => inside<k, S>(&b) }
}
```

The type checker accepts this program, and elaboration refused it because
the Core binder had no place for `k`. Likewise a binder bounded `Copy` was
refused: the Core binder recorded `?Discard` and nothing else.

## Design

A Core binder is `(bounds, ?Discard, Copy)`; a bound is
`(trait, arguments, index terms)`. Index terms may mention the function's
logical variables and the trait value type's own logical binders, and are
substituted with them. The bound set is ordered by trait as before, so index
terms never change the slot of a table (`core.any.dyn`).

- **Construction** checks each witness against its bounds with the index
  terms substituted, as `core.check.trait` checks a type parameter's bound,
  and checks `Copy` of the witness when the binder has it.
- **Open** gives each opened type its binder's bounds with their index
  terms, and `Copy` when the binder has it.
- **Kernel type** (`core.any.kernel`): the constant names the binders'
  traits, arguments, `?Discard` and `Copy`, and not the index terms.
- **Logical trait values** (`core.any.held`): the permission type that
  names the trait value type abstracts the index terms with the other parts
  it abstracts, so the index terms are its indices.

## Rules

| Rule | Examples |
|---|---|
| `core.any.type` | `litmus-packages/trait-value-binder-forms/indexed-bound.accept.json`, `litmus-packages/trait-value-binder-forms/copy-binder.accept.json`, `litmus-packages/trait-value-binder-forms/indexed-bound-other-index.reject.json`, `litmus-packages/trait-value-binder-forms/copy-binder-differs.reject.json` |
| `core.any.construct` | `litmus-packages/trait-value-binder-forms/indexed-bound.accept.json`, `litmus-packages/trait-value-binder-forms/copy-binder.accept.json`, `litmus-packages/trait-value-binder-forms/copy-binder-witness-not-copy.reject.json` |
| `core.any.held` | `litmus-packages/trait-value-binder-forms/indexed-bound.accept.json`, `litmus-packages/trait-value-binder-forms/indexed-bound-other-index.reject.json` |
| `core.any.kernel` | `litmus-packages/trait-value-binder-forms/indexed-bound.accept.json`, `litmus-packages/trait-value-binder-forms/copy-binder.accept.json`, `litmus-packages/trait-value-binder-forms/indexed-bound-other-index.reject.json`, `litmus-packages/trait-value-binder-forms/copy-binder-differs.reject.json` |

The Lean model's chapter 13 cases for these rules (bound at another index, Copy witness, Copy binder copied, logical trait value at another index) are exported on the build branch.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None at the surface: these are forms the type checker already accepts. |
| Contracts, logic and proofs | A run-time trait value's snapshot does not depend on bound indices. |
| Ownership and permissions | A logical trait value's permission type is indexed by its bound indices. |
| Erasure and runtime behavior | None: index terms are erased; `Copy` changes no layout. |
| Modules, compilation and caching | The Core JSON form of a binder changes: `[bounds, [maybeLinear, copy]]`, a bound `[trait, [args, indices]]`. |
| C interoperability | None. |
| Diagnostics | Two refusals of elaboration go away. |
| Trust model and Lean model | Lean model changed first; the kernel type stays an opaque constant. |

## Alternatives

- **The kernel type depends on bound indices** (decision B1, not chosen):
  each index term would become a hole of the opaque constant. More precise,
  but index terms have no kernel type yet in that position.
- **Keep refusing** these forms: leaves accepted surface programs without a
  Core.

## Prior art

Rust's `dyn Trait<'a>` keeps lifetimes in the type but erases them at run
time, as B1 does for the snapshot.

## Unresolved questions

None. B1 and B2 are decided; see the issue.
