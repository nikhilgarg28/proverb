# RFC 0166: A memory cell records the exact type of its value

- **Status:** draft
- **Issue:** issues/cells-forget-the-exact-type.md
- **Supersedes:** none

## Summary

A program without any `trusted` code can prove `read === 7` while `read` is 20. The
compiler accepts it today. The cause is the record that typed memory keeps of a
stored value: it says what the value is to proofs, and not which type it was stored
with. So a claim to a cell of one type can become a claim to a cell of another.

With this RFC the record also holds the value's *exact type*: the type with all its
arguments, those that only proofs use included. Two values have one record only if
they have one type.

No syntax changes, and nothing changes at run time. In the library only the function
that makes a record changes. One thing is refused that wasn't: a type that names typed records in its
arguments, such as `Holding<HeapStake, Heap, x>`, can't be stored in memory or used
for an ordinary type parameter. The compiler does not support storing one today
either.

This is a hole in what is on main, so the build should come before other work on
memory. Nothing of the fix is built yet. The examples below were run on the compiler of
2026-12-26. It accepts seven of the eight programs that this RFC refuses, and refuses
`stake-in-a-cell` for another reason (P0300).

## Motivation

Proofs see less of a type than there is, because a snapshot of a snapshot is the
snapshot. These two types are one type to them, and both take 8 bytes. But the
bytes belong to different parts:

```proverb-loose
let left:  (u64, Snap<u64>) = (number, snap!(noted));
let right: (Snap<u64>, u64) = (snap!(number), noted);
```

So a cell with `left` and a cell with `right` have the same record today, and a
program may trade the claim to the one for a claim to the other. It then takes the
value out, reads the second part, and has a proof that it is `noted` while the bytes
are those of `number`.

It gets worse with types that are rights. A module can declare a right to a number
and keep its fields to itself:

```proverb-loose
#[derive(Phantom, !Discard)]
pub struct Token<n: Nat> { .. }
```

`Token<5>` and `Token<7>` have the same record. Whoever holds one of each can store
the `Token<5>` and take out a second `Token<7>`. Every library that hands out rights
relies on this not being possible.

The [issue](../../issues/cells-forget-the-exact-type.md) has both programs in full.
The Lean model of memory has the type in every record, so its proofs already
assume what this RFC adds.

## Design

### What a record says

```proverb-loose
rec_of<(u64, Snap<u64>)>(v, true) === rec_of<(Snap<u64>, u64)>(w, true)   // no proof
rec_of<Token<5>>(v, false)        === rec_of<Token<7>>(w, false)          // no proof
rec_of<Token<n>>(v, false)        === rec_of<Token<m>>(w, false)          // from `n === m`
```

The exact type of a value is a logical value itself. Nobody writes it: `rec_of<T>`
gets that of `T`, as it gets `T`'s size today. Two exact types are equal when they
are the same declaration, or the same built-in form, at equal arguments:

| Argument | Equal when |
|---|---|
| A type of values that run | Its exact types are equal |
| A type of the logic, such as `Nat` or `ModelOf<T>` | It is one type to the type checker |
| A value, such as a number, a lifetime or an address | The values are equal (`===`) |
| A proof | Always |

A value of the third kind may be a variable, so `Ref<k, T>` for two lifetimes has two
exact types, unless the lifetimes are equal.

### Generic code

Inside `fn f<T>(..)` the exact type of `T` is unknown, one for each `T`. A type made
of `T` has one computed from it. An associated type has one of its own, or that of
the type a bound fixes it to:

```proverb-loose
fn f<S: Source<Item = u32>>(..)    // `S::Item` has the exact type of `u32`
```

A type that a trait value hides has an unknown one, new each time it is opened. All
of this is how sizes work since [RFC 0112](0112-sizes-known-to-proofs.md).

### Types without one

A record can hold a value of any ordinary type, so it has to be of the next level up
([RFC 0159](0159-type-levels.md)). The exact type is part of the record. It holds
the values that stand as arguments in the type, so those have to be ordinary:

```proverb-loose
Holding<HeapStake, Heap, x>    // `x` holds records: no exact type
Grant<u64, a, FULL>            // `a` is an address: fine
Kept<a>                        // has a `Grant` as a field: fine
```

Only arguments count, not fields. A `Grant` is made of a `Holding` like the first
line, and it can still be stored, because its own arguments are ordinary. Without
this limit a record could hold a value that holds that record, and Lean's rules
about levels forbid it for the same reason.

RFC 0159 lets a plain type parameter take such a type, because its fields are
ordinary. This RFC takes that back. Then every plain parameter `T` has an exact
type, and generic code may store a `T` without asking for more:

```proverb-loose
fn id<T>(x: T) -> T { x }
id<Holding<HeapStake, Heap, x>>(claim)
```

```text
error[P0336]: `Holding<HeapStake, Heap, x>` names typed records, so it can't be used for `T` of `id`
```

A function that is meant for such claims takes the stake as a parameter, as
`foundation::corp` does everywhere: `fn g<S: Charter, K: Corp, x: S>(h: Holding<S, K, x>)`.

### Whether a value may be copied

`copyable<T>()` says whether a stored value may be copied or lost where it is. To
proofs it is only a name, and it has the same mistake: it can be proved today that a
`Token<5>` and a snapshot of one answer alike, which is false. Nothing on main draws
a fact from that. It becomes a function of the exact type, so that it can be given a
meaning later
([issue](../../issues/proofs-do-not-know-which-values-may-be-lost.md)).

### In the core

The logic gets one inductive type for exact types, in `Type 1`, next to the record.
Written loosely as a Rust enum:

```rust
enum ExactType {
    Name(Nat),                             // a declaration, a built-in form, a length
    Apply(Box<ExactType>, Box<ExactType>), // one argument more
    Logic(Type, Box<ExactType>),           // a type of the logic, and how it was written
    Value(A),                              // a value of any ordinary type `A`, as an argument
    Under(fn(A) -> ExactType),             // a tuple part that names an earlier part, of type `A`
}
```

It has the constructors, recursor and injectivity of any inductive type, so the
trusted kernel learns nothing new. What is new and trusted is the function from a
type to this value. It has to give different values for different types, and Lean
proves that of its version, as it did for the key behind `TypeId`.

A type parameter brings one more hidden logical value, after its snapshot type, its
model and its layout. A use puts it in only where the function mentions it.

### Arguments as they are written

A type of the logic reaches the core only as what it is to proofs. That loses a
difference that the type checker makes. On a 64-bit target the models of these two are
one type, and each `Right` can still have functions, or an implementation, of its own
([RFC 0072](0072-model-heads.md): "go by the type as written"):

```proverb-loose
impl Right<ModelOf<Wrap<usize>>> { fn redeem(self) -> u32 { .. } }
impl Right<ModelOf<Wrap<u64>>>   { fn cancel(self) -> u32 { .. } }
```

So such an argument now carries how it was written as well (`core.type.written`), and
the exact type uses that. The core also compares it when it compares two types. Today it
would let a value of the one type pass for the other. The type checker never asks it
to, so no program is known that gets this past the compiler without going through a
memory cell.

## Rules

| Rule | Examples |
|---|---|
| `mach.model` | `litmus/machine/record-for-equal-numbers.accept.prvb`, `litmus/machine/claim-to-another-type.reject.prvb` |
| `mach.type` | `litmus/machine/record-for-equal-numbers.accept.prvb`, `litmus/machine/record-of-associated.accept.prvb`, `litmus/machine/grant-in-a-cell.accept.prvb`, `litmus/machine/record-for-swapped-parts.reject.prvb`, `litmus/machine/record-for-another-number.reject.prvb`, `litmus/machine/record-for-another-implementation.reject.prvb`, `litmus/machine/record-for-another-written-argument.reject.prvb`, `litmus/machine/copyable-of-a-snapshot.reject.prvb`, `litmus/machine/claim-to-another-type.reject.prvb`, `litmus/machine/claim-to-another-number.reject.prvb` |
| `logic.level.arg` | `litmus/machine/grant-in-a-cell.accept.prvb`, `litmus/machine/stake-in-a-cell.reject.prvb` |
| `core.level.check` | `litmus/machine/grant-in-a-cell.accept.prvb`, `litmus/machine/stake-in-a-cell.reject.prvb` |
| `core.type.written` | `litmus/machine/right-through-two-bounds.accept.prvb`, `litmus/machine/record-for-another-implementation.reject.prvb`, `litmus/machine/record-for-another-written-argument.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A type whose arguments hold typed records is refused for a plain type parameter (P0336). Nothing else in signatures changes. |
| Contracts, logic and proofs | Fewer records are equal. A proof that two cells have one record now needs their types' logical arguments to be equal. |
| Ownership and permissions | A claim to a cell can't be traded for one that names another type. |
| Erasure and runtime behavior | None. The record and the exact type are erased. |
| Modules, compilation and caching | One more hidden value for each type parameter whose record a function mentions. Expected cost: small, since only code that stores values mentions it. The build measures std's check before and after, and comes back to the owner if it is over 5%. |
| C interoperability | None. |
| Diagnostics | P0336 also names a type that names records in its arguments. A false equation of two records is P0312, as for any other. |
| Trust model and Lean model | The function from types to exact types is trusted in Rust, compared with Lean's on the shared programs, and proved in Lean to keep different types apart. `trusted.memory` now matches the Lean model of memory, whose records already have the type. |

## Alternatives

- **Record only what the bytes are**, which type stands where at run time. It is
  enough for the first program and not for the second: a `Token` has no bytes.
- **Make a snapshot of a snapshot a type of its own.** Then the two tuples differ to
  proofs. It changes what `Snap` means everywhere, and `Token<5>` and `Token<7>`
  still have one record.
- **Forbid `Snap` in types that exist at run time.** std returns such types, and
  RFC 0112 turned this down for the same reason.
- **Ask for a bound,** such as `T: Typed`, wherever a value is stored. `Vec`, `Box`
  and every generic function that uses them would need it, and types with a lifetime
  could not have it. `TypeId` works that way, and refuses them.
- **Put the exact type into the layout,** which each parameter brings already. Fewer
  hidden values, but a layout is two numbers for most types, and it would become as
  large as the type in every proof about a size.
- **Put the type into the claim instead of the record.** The claim to a cell would
  say it, but the claim is a value of the same logic, so it would need the exact type
  as well.
- **Add a law that keeps `Holding::exchange` from changing the type.** The Heap's
  exchange is only one way: every Corp has its own rules and may compare records.

## Prior art

- [RustBelt](https://plv.mpi-sws.org/rustbelt/popl18/) has no such question: a
  location holds plain bytes, and what type they have is said by an invariant about
  them, not by a record.
- [Verus](https://verus-lang.github.io/verus/verusdoc/vstd/raw_ptr/struct.PointsTo.html)
  has the type in the claim: `PointsTo<T>`. Its verifier knows `T` as a type of Rust.
  Our logic has no types of values that run, only those of their snapshots, so it
  needs a value that stands for one.
- Haskell's [`TypeRep`](https://hackage.haskell.org/package/base/docs/Type-Reflection.html)
  is such a value: names and applications, with a proof of equal types from equal
  ones.

## Unresolved questions

None for the owner but whether to accept it. If accepted, the build goes in this order,
each step tested before the next:

1. The Lean model: the value, its function, the proof that it keeps types apart, and
   the new hidden value of a type parameter. New test programs for the comparison.
2. The Rust kernel and the elaborator, then `pack_record` in
   `foundation/typed/typed.prvb`.
3. std's check, with its time before and after. The examples of this RFC.

The part about levels (`logic.level.arg`, `core.level.check`) is built with RFC 0159.
Until then such a type gets today's error or P0300.
