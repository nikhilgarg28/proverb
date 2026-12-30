# RFC 0205: Naming a value that is proven to exist

- **Status:** proposed
- **Issue:** issues/name-what-exists.md
- **Supersedes:** none

## Summary

Some proofs know that a value exists and not which one. This RFC adds one trusted function, `witness`, that gives such
a value a name in code that isn't a logic function. The specification admits this already (`logic.choice`) and names two
functions for it, `choose` and `choose_spec`. Neither was ever built, and both can only be used inside logic.

`Mutex` needs it. With it, the lock works in a copy of std. Nothing of it is on main.

## Motivation

A lock is held by nobody in particular. Whoever takes it gets the right to the value, and knows only that *some* value
is there, since other threads have changed it in the meantime:

```proverb
let key = match try_take(word, &lock) { .. };   // the right to some `T`: exists |x| key owns x
```

To go on, the claim to the value has to be written down with a state, and the state names the value. A `match` can
take `exists` apart, but only inside a proof: its result can't become the type argument of something that the function
returns. So the program is stuck with a right that it can't use.

## Design

```proverb
#[attr(Erase)]
pub trusted "What is proven to exist can be named (`logic.choice`)"
fn witness<X: ?Send + Logical + Copy>(p: X -> Prop, h: @(exists |x: X| p(x))) -> (x: X, is: @(p(x)));
```

```proverb
// The half of an even number, known only from the proof that it is even.
#[attr(Erase)]
fn half(n: Nat, even: @(exists |k: Nat| n === k + k)) -> (k: Nat, is: @(n === k + k)) {
    witness(|k: Nat| n === k + k, even)
}
```

- The caller proves that a value exists. Without a proof the call is refused.
- `x` is logical, so it is erased. No code that runs can use it, and `witness` itself costs nothing.
- Nothing is known of `x` but `p(x)`. Two calls with the same arguments may give different values.
- `X` must be `Copy`. What gives an exclusive right to something never is, so no such right can be made this way.

It is in `foundation::logical` and open to everybody, as the specification says of `choose`. A library's own lock needs
it as much as std's. `choose` and `choose_spec` stay in the rule. They could be built on top of the same principle when
a logic function needs them.

### What was run

`witness` in a copy of foundation, the three examples below, and a `Mutex` that uses it once, in the step that takes the
lock. The three examples give the verdicts in the table. A branch on such a value is refused as well, today
with an error that only says that it isn't supported. The generated code of the lock has nothing of `witness` in it.

## Rules

| Rule | Examples |
|---|---|
| `logic.choice` | `litmus-packages/logic/witness-of-what-exists.accept.json`, `litmus-packages/logic/witness-without-proof.reject.json`, `litmus-packages/logic/witness-in-running-code.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One function in `foundation::logical`. |
| Contracts, logic and proofs | A value from `exists` can be named outside a proof. |
| Ownership and permissions | None: `X` is logical. |
| Erasure and runtime behavior | The call is erased. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | The existing errors for a missing proof and for a logical value in running code. |
| Trust model and Lean model | One new row, `trusted.witness`. It follows from Lean's `Classical.choose` and `Classical.choose_spec`, which promise more: a function, with equal results for equal arguments. |

## Alternatives

**Keep the value in the lock's own books**, so that taking the lock tells which value it is. No new trust, but the books
would be written for one type `T` at a time, with longer proofs, and channels would need the same again.

**Build `choose` and `choose_spec` instead.** They are functions of the logic, so the kernel and its Lean model would
both have to learn about choice. That is a larger change, and the lock needs only this form.

**Let `match` on `exists` give a value to running code.** That changes a rule of the logic for every program.

## Prior art

Lean, Coq and Isabelle have the principle as an axiom (`Classical.choice`, `ClassicalEpsilon`, `SOME`). Verus has
`choose`, and Dafny has `:|` for ghost variables.

## Unresolved questions

[The issue](../../issues/name-what-exists.md) records the owner's choice of this function over the alternative without new
trust. It asks for the acceptance of this text.

One adversarial review found no way to misuse the function, and five small mistakes in the text, which are repaired.
