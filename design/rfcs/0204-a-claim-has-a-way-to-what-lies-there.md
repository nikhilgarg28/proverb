# RFC 0204: A claim has a way only to what lies there

- **Status:** proposed
- **Issue:** issues/a-claim-has-a-way-to-what-lies-there.md
- **Supersedes:** none

## Summary

RFC 0193 lets the author of a claim prove which types the claim owns, and that nobody else owns the same value. The
check for ownership circles goes by these proofs. As written, no lock can give them, so every `Mutex<T>` would count as
owning every type, and any struct that reaches itself through one would be refused.

This RFC corrects the two statements. They speak of the value that lies behind the lock now, and no longer of every
value that could ever lie at such a place. The second one gets two demands in return, so that no second handle can lock
or unlock, or read what is inside. `Mutex<T>` then has both proofs. They are written and pass in a copy of std. Main has
no `Mutex` and doesn't have these traits yet.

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

`Sole` now speaks of one memory with three parts: this claim, the stake `y` of any other claims, and the rest `m`, which
has the deposits. It asks for three things:

```proverb
pub trait Sole<K: Corp, I>: State<K::Stake, I> {
    // 1. No value has a way from this claim and from `y`.
    logic fn sole(.., both: @(K::books(v, join(Self::stake(self, i), join(y, m))))) -> ..;
    // 2. While this claim has a way to a value, nobody gets at the value with `y`.
    logic fn covered(..) -> ..;
    // 3. Where a key may lie at a place of this claim, `y` allows no access to the place,
    //    whether a key lies there now or not.
    logic fn guarded(..) -> ..;
}
```

For a `Mutex`, either the key lies at the word, and then nobody else owns the value or can access it. Or somebody has
the key, and then nothing lies at the word, so the claim has no way to the value. The word itself is always the claim's
alone. For memory that is `Exact` (`corp.send`), such as the Heap, the second and third follow from the first and from
the laws of `Exact`, so `Box` and `Vec` get them by one lemma.

"Nobody gets at the value" means that `y` allows no access to its first byte, which every loan of the value needs. A
value of no size has no bytes, so there the proof shows a memory that the books accept with `y` and that doesn't have the value. Then `y` can't tell what is there, and
nothing can be borrowed with it.

### Two sentences next to it

`types.owner.circle` says that a store into a shared place needs no proof about who owns it. That was meant for types
that can't lead back to themselves. The rule accepts some that can, such as a chain of locks, and the argument below
needs `corp.owns` for them. So the sentence now says that no way at all may lead back.

The rule's sentence on `Still` also gets repaired. It said that the value is the same in every memory. It now says from
which memory the way counts, which is what was built.

### Why this is enough

The check for circles must make sure that a value which has to be ended is never lost. Suppose that it were lost: the
program can reach it no more, and it wasn't ended. Take the memory at that moment. The books hold for it, and they
count every stake: the ones in claims, and the ones that lie as deposits.

- Some stake owns the value (`corp.owns`). If it is in a claim, that claim has a way to the value. If it is a deposit,
  another stake owns the place where it lies, and that one is no deposit (`mach.atomic.step`), so it is in a claim. The
  deposit is one of the other stakes in this memory, so that claim has a way to the value too, by the corrected words.
- So some claim leads to the value, by `Over` to its right type. The claim is a part of another value, which is lost
  as well, and so on. The memory is finite, so this goes in a circle.

The argument looks at one memory only, so a deposit that isn't in it doesn't matter. `types.owner.circle` refuses the
types of the circle if it passes a claim that is shared and one that is open. Two kinds are left:

- **Nothing on it is open.** Then no value on it can change, and the value that was finished first would have to hold a
  claim to one that didn't exist. This is as in RFC 0134.
- **Nothing on it is shared.** Each claim on it is `Sole`, and this RFC changes what that means, so it has to be looked
  at again.

Take the step that closes such a circle. Before it, some claim `c` with a way to the value is outside, and after it `c`
is inside. If `c` leads to the value at that time, some claim has to store `c` there. `corp.owns` asks that no other
stake owns the place right after a store, and `c`, or the key that lies at its word, does. So only `c` itself could make
the store, and it can't be lent for it while it is being moved.

A lock has one more way to try it, since its key is a claim of its own. Take the key of `n.next`, and store `n` in the
place that the key opens. Now the key has to go back to the word. By the third demand only the word's own claim allows
that step, and it is inside `n`. By the second one, once the key lies at the word, nobody could read `n` with another
claim. So the word's claim can only be reached through the key, which would have to be lent and given away in the same
step. The borrow checker refuses that. The program is left with a key in its hand, and a key can't be dropped.

Without the last two demands there would be a hole. A library's lock could have two handles, one that owns the word and
one that owns nothing but may unlock. The first could go into the lock while the second gives the key back. The old
statement refused such a lock, for the wrong reason that it refused all of them. A lock with two such handles now counts
as shared, as `Receiver<T>` does.

This is an argument on paper. The Lean model of the circle check is told which claims are shared, before and after this RFC.

### What was run

In a copy of std and foundation, checked by the compiler of PR 864 with the build of RFC 0193:

- `Over` for the three states of a `Mutex<T>` (the lock's claim, the key and the claim to give the memory back), and
  `Sole` with all three demands for the first.
- The proofs of `Box`, `Vec`, `Arc`, `Weak`, `Atomic` and the Heap's claims pass with the corrected statements.
- `Node` above is accepted and `Ring` is refused with P0338.
- Four threads that add to one `Arc<Mutex<u64>>` 800,000 times end with the right sum, on all three backends.

This `Mutex` is an experiment. It can be made, taken apart, and have its value replaced or added to. The lock block,
`Guard` and `try_lock` weren't tried, and its value must have a size. It rests on one more trusted function, which is a question of its own.

## Rules

| Rule | Examples |
|---|---|
| `types.owner` | `litmus-packages/threads/links-that-cannot-close.accept.json`, `litmus-packages/threads/node-owns-itself.reject.json` |
| `types.owner.circle` | `litmus-packages/threads/links-that-cannot-close.accept.json`, `litmus-packages/threads/circle-through-once.reject.json` |

No example changes its verdict. `links-that-cannot-close` has a chain of locks in it already, which RFC 0134 meant to
accept.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Over`, `Sole` and `Still` keep their names, types and use. |
| Contracts, logic and proofs | Proofs of `Over` and `Still` get one more fact to use. The proof of `Over` has to cover copyable values too, as the rule says; the first build left them out. `Sole` asks for three proofs. The two new ones took about 250 lines for the lock and 50 for `Box`. |
| Ownership and permissions | A lock's claim can be shown to lead to its `T` alone and to be its only owner. |
| Erasure and runtime behavior | None. All of it is proofs. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | None. |
| Trust model and Lean model | No new trusted function. That `Sole` is enough rests on the argument above, as before. The model of the type checker only asks whether a state implements the traits, so it stays as it is. |

## Alternatives

**Make `brings` narrower**, so that a word's own claim says which key may lie there. The rule for deposits is given for a
place and a value, before any claim is known, so a claim's stake would have to become a part of it, and every step on
an atomic would have to prove more.

**Take the compiler's word for `Mutex`.** The compiler would know a library type, and a library's own lock would still
have no proof.

**Keep the rule.** Then a struct can't reach itself through a lock, not even where each node has one owner.

**Only the first demand.** This was the first draft, and it has the hole described above.

## Prior art

Rust doesn't check for circles: `Arc<Mutex<Node>>` can leak. In Iris, the logic behind RustBelt, a lock's invariant
says that the value's ownership is in the lock while it is unlocked and with the holder otherwise. The corrected
statements say the same about one memory.

## Unresolved questions

[The issue](../../issues/a-claim-has-a-way-to-what-lies-there.md) asks for the owner's acceptance. The change goes into
the build of RFC 0193, which is not on main yet.

One adversarial review found the hole with two handles, one like it through a claim that may only read, and the wrong
sentence on `Still`. A second look at the repairs found no way around them, and the sentence about stores. All of it is
repaired, and the proofs were done again.
