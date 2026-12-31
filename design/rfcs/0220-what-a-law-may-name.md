# RFC 0220: laws about a value's model and about const parameters

- **Status:** draft
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

The core checks the logical members of a trait against one type, the trait's *interface*. Today that type depends on model types only. This RFC lets it depend on two more things: the function
from a value to its model, and the value of a const parameter of the trait. Two parts of accepted RFCs need this:

- the trait `Structural` of [RFC 0052](0052-static-data.md), without which a struct or enum of your own can't be a const argument;
- traits with a const parameter, which [RFC 0138](0138-constants.md) accepts.

No program gets a new syntax, and none that is accepted today is refused. Accepting this RFC authorizes the change in the Lean model, the core and the elaborator, and then `Structural` in std.

## Motivation

```proverb-loose
trait Structural: Eq {
    logic fn identical(a: Snap<Self>, b: Snap<Self>, h: @(Self::model(a) == Self::model(b))) -> @(a === b);
}
trait Window<const N: usize> {
    logic fn start(i: Nat) -> Nat;
    logic fn inside(i: Nat, h: @(i < N)) -> @(Self::start(i) < N);
}
```

Both are P0300 today, "not supported yet". The first law names the model of a value of type `Self`, and the second names `N`.

## Design

Written as Rust, what the core has for a trait is a generic struct of its logical members, and each implementation has one value of it, the witness:

```proverb-loose
// today: the parameters are model types
struct WindowLaws<SelfModel> { start: fn(Nat) -> Nat, .. }

// with this RFC
struct WindowLaws<SelfModel, const N: usize> { start: fn(Nat) -> Nat, inside: .. < N }
struct StructuralLaws<SelfModel, SelfSnap, model_of: fn(SelfSnap) -> SelfModel> { identical: .. }
```

So the interface gets more parameters, and only those that the trait asks for:

- **A model function.** The trait marks `Self`, a type parameter or an associated type without parameters of its own. The interface then also takes that type's snapshot type and its model function.
- **A const parameter.** The interface takes the value, and for a `usize` also the fact that it fits in one. Those are the variables that a const parameter in scope has already.

**Where a bound is used**, `T: Structural`, the core fills in the variables that `T` brings into scope today: its snapshot type, its model type and its model function. **Where a type is known**, it fills in that type's own. An
implementation for `bool` must therefore have a witness for `bool`'s real model function. The program can't choose another.

**Why no wrong proof gets through.** The interface is an ordinary type of the kernel with more parameters, and a witness is an ordinary term that the kernel checks against it. No axiom and no new kernel rule is added. What has to be right is that both sides
fill in the same thing. A proof made for an unknown `T` holds for every model function, so also for the real one.

**Laws that lead back to themselves.** A hand-written model may use a law of its own type, whose statement names that model:

```proverb-loose
impl Model for Loop { type M = Bool; logic fn model(s: Snap<Self>) -> Bool { .. Loop::same(..) .. } }
impl Faithful for Loop { logic fn same(a: .., b: .., h: @(Self::model(a) === Self::model(b))) -> @(a === b) { .. } }
```

The model is a definition of the kernel, and a definition may use only what comes before it. So where the proof of `same` uses the model, the model can't use `same`. Where the proof doesn't use the model, there is no circle: the proof stands on its own, and only its statement names the model. The kernel checks the
statement after both. An implementation is still no evidence for its own law ([gen.trait.laws](../../spec/07-generics.md)).

**What stays unsupported.** A law that needs the model of an associated type with parameters of its own (`type Inside<k: Self::Key>`) stays P0300.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md).

| Rule | Examples |
|---|---|
| `core.check.trait` | `litmus-packages/constants/law-of-a-model.accept.json`, `litmus-packages/constants/law-of-a-model-with-less.reject.json`, `litmus-packages/constants/law-of-a-const-parameter.accept.json`, `litmus-packages/constants/law-of-a-const-parameter-false.reject.json` |

These examples have not run: the compiler refuses all four traits today. The proofs in them were tried as ordinary logic fns, and the two wrong ones fail there with the error that the examples expect.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None for programs. |
| Contracts, logic and proofs | Laws can name the model of a value and a const parameter. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. Interfaces and witnesses are erased. |
| Modules, compilation and caching | A trait that marks nothing has the same interface as today, so std's stored form and its check stay as they are until `Structural` is added. |
| C interoperability | None. |
| Diagnostics | Two uses of P0300 go away. |
| Trust model and Lean model | The core's check of traits is trusted (`trusted.core-checker`) and gets a few lines more, in the two places that build an interface's arguments. The Lean model comes first, with wrong programs for each: a witness for another model function, for another value, and for a type that a trait value hides. |

## Alternatives

- **A law without the model.** `Structural` could say `a == b` on snapshots only. But `==` on a type is defined on models, so proofs about `==` would not get to `===`, which is what the trait is for.
- **A member that returns the model.** The trait could have a hidden logical member `model_of`, and its laws could use that. Generic code would then have two functions, that member and the real model, and nothing that says they are equal.
- **`Structural` as a rule of the compiler.** The type checker could judge which types qualify, without a law. A mistake there could then prove something false, and the language would know one more library trait.
- **Leave it out.** Then const arguments stay numbers, `bool`, `char` and texts, and traits have no const parameters.

## Prior art

In Lean and Coq a type class may take any value as a parameter, so its laws can name a function or a number. Rust's traits take const parameters, but Rust has no laws.

## Unresolved questions

None.
