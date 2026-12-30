# RFC 0204: A claim has a way only to what lies there

- **Status:** draft
- **Issue:** issues/a-claim-has-a-way-to-what-lies-there.md
- **Supersedes:** none

## Summary

RFC 0193 lets the author of a claim prove which types the claim owns, and that nobody else owns the same value. The
check for ownership circles goes by these proofs. As written, no lock can give them, so every `Mutex<T>` would count as
owning every type, and any struct that reaches itself through one would be refused.

This RFC corrects the two statements. They speak of the value that lies behind the lock now, and no longer of every
value that could ever lie at such a place. `Mutex<T>` then has both proofs. They are written and pass in a copy of std.
Main has no `Mutex` and doesn't have these traits yet.

## Motivation

```proverb
struct Node { value: u64, next: Mutex<Option<Box<Node, Malloc>>> }   // fine: each node has one owner
struct Ring { value: u64, next: Mutex<Option<Arc<Ring>>> }           // error: a node could own itself
```

A `Mutex<T>` keeps its value in memory, beside a word that says whether it is locked. While it is unlocked, the right
to the value (the *key*) lies at that word as a *deposit* (`mach.atomic.step`). Whoever locks takes the key, and leaves
it there again on unlocking. The `Mutex` itself has a claim to the word.

To accept `Node`, the compiler has to know that the claim leads to a `T` and nothing else, and that no second claim
leads to the same `T`. RFC 0193 says how to prove it, in terms of the values to which a claim "has a way": those it
owns, and those "that a deposit may own" at a place it owns. Two things go wrong for a lock:

1. *May* is too wide. Which deposits may lie at a word is a rule for all locks at once, so it allows the key of any
   value of any type. By that, the claim has a way to everything.
2. "No other stake that is valid together with this one has a way to the value" is false. While somebody has locked the
   `Mutex`, that key is valid together with the claim, and the key owns the value.

## Design

A deposit counts for a claim only if it *lies there*: it may lie at a place that the claim owns, and it is a part of the
other stakes in the same memory. In the traits, `rest` is what all others have:

```proverb
// the claim `x` has no way to the value at `l`, in a memory where all others have `rest`
!K::owns(x, l) && forall |b, u, d, m|
    K::owns(x, b) ==> K::brings(b, u, d) ==> rest === join(d, m) ==> !K::owns(d, l)
```

Only `rest === join(d, m)` is new. `Over` and `Still` use this where they had the wider condition.

`Sole` now speaks of one memory with three parts: this claim, the stake `y` of any other claim, and the rest `m`, which
has the deposits. For every value, this claim or the other one has no way to it:

```proverb
logic fn sole(
    self, i: I, v: View, y: K::Stake, m: K::Stake, l: Loc,
    both: @(K::books(v, join(Self::stake(self, i), join(y, m)))),
) -> @(/* no way from this claim, with `m` */ || /* no way from `y`, with `m` */);
```

For a `Mutex`, either the key lies at the word, and then nobody else owns the value. Or somebody has the key, and then
nothing lies at the word, so the claim has no way to the value.

### Why this is enough

The check for circles must make sure that a value which has to be ended is never lost. Suppose that it were lost: the
program can reach it no more, and it wasn't ended. Take the memory at that moment. The books hold for it, and they
count every stake: the ones in claims, and the ones that lie as deposits.

- Some stake owns the value (`corp.owns`). If it is in a claim, that claim has a way to the value. If it is a deposit,
  another stake owns the place where it lies, and that one is no deposit (`mach.atomic.step`), so it is in a claim. The
  deposit is one of the other stakes in this memory, so that claim has a way to the value too, by the corrected words.
- So some claim leads to the value, by `Over` to its right type. The claim is a part of another value, which is lost
  as well, and so on. The memory is finite, so this goes in a circle, and `types.owner.circle` refuses the types of
  such a circle.

The argument looks at one memory only, so a deposit that isn't in it doesn't matter.

A locked `Mutex` leads to nothing for a while, and its value belongs to whoever has the key. The key is a claim with a
state of its own, which names `T` as well. So a type with a key in it leads to `T` in its own right.

A type that reaches itself only through claims that aren't shared is accepted, so no program may close such a circle.
Closing it means to put the last claim that leads to a value into that same value. With `Box` the borrow checker refuses
that: the box would be moved while it is lent. A lock has one more way to try it, since its key is a claim of its own.
Take the key of `n.next`, and store `n` in the place that the key opens. Now the key has to go back to the word, and the
word's claim is inside `n`, behind the key. The step would need the key by value and a loan from what is behind it, at
the same time, which is refused too. So the program is left with a key in its hand, and a key can't be dropped. `Sole`
is what makes this the only way: no second claim leads to the value from outside while the first one goes in.

### What was run

In a copy of std and foundation, checked by the compiler of PR 864 with the build of RFC 0193:

- `Over` for the three states of a `Mutex<T>` (the lock's claim, the key and the claim to give the memory back), and
  `Sole` for the first.
- The proofs of `Box`, `Vec`, `Arc`, `Weak`, `Atomic` and the Heap's claims pass with the corrected statements.
- `Node` above is accepted and `Ring` is refused with P0338.
- Four threads that add to one `Arc<Mutex<u64>>` 800,000 times end with the right sum, on all three backends.

This `Mutex` is an experiment and rests on one more trusted function, which is a question of its own.

## Rules

| Rule | Examples |
|---|---|
| `types.owner` | `litmus-packages/threads/links-that-cannot-close.accept.json`, `litmus-packages/threads/node-owns-itself.reject.json` |

No example changes its verdict. `links-that-cannot-close` has a chain of locks in it already, which RFC 0134 meant to
accept.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Over`, `Sole` and `Still` keep their names, types and use. |
| Contracts, logic and proofs | Proofs of `Over` and `Still` get one more fact to use, so earlier ones still pass. `Sole` takes the memory and the rest as well. |
| Ownership and permissions | A lock's claim can be shown to lead to its `T` alone and to be its only owner. |
| Erasure and runtime behavior | None. All of it is proofs. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | None. |
| Trust model and Lean model | Nothing new is trusted. The model of the type checker only asks whether a state implements the traits, so it stays as it is. |

## Alternatives

**Make `brings` narrower**, so that a word's own claim says which key may lie there. The rule for deposits is given for a
place and a value, before any claim is known, so a claim's stake would have to become a part of it, and every step on
an atomic would have to prove more.

**Take the compiler's word for `Mutex`.** The compiler would know a library type, and a library's own lock would still
have no proof.

**Keep the rule.** Then a struct can't reach itself through a lock, not even where each node has one owner.

## Prior art

Rust doesn't check for circles: `Arc<Mutex<Node>>` can leak. In Iris, the logic behind RustBelt, a lock's invariant
says that the value's ownership is in the lock while it is unlocked and with the holder otherwise. The corrected
statements say the same about one memory.

## Unresolved questions

[The issue](../../issues/a-claim-has-a-way-to-what-lies-there.md) asks for the owner's acceptance. The change goes into
the build of RFC 0193, which is not on main yet.
