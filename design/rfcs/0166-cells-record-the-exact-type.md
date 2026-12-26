# RFC 0166: A memory cell records the exact type of its value

- **Status:** proposed
- **Issue:** issues/cells-forget-the-exact-type.md
- **Supersedes:** none

## Summary

A program without any `trusted` code can prove `read === 7` while `read` is 20. The
compiler accepts it today. The cause is the record that typed memory keeps of a stored
value: it says what the value is to proofs, and not which type it was stored with. So a
claim to a cell of one type can become a claim to a cell of another.

With this RFC the record also holds the value's *exact type*: the type with all its
arguments, those that only proofs use included. Two values have one record only if they
have one type.

No syntax changes, and nothing changes at run time. In the library only the function that
makes a record changes. A few things are refused that weren't: a type with a Heap stake
among its arguments, such as `Holding<HeapStake, Heap, x>`, can't be stored, and can't be
given to an ordinary generic function. std does neither anywhere, and `Grant`, which is
what programs pass around, is not affected.

This is a hole in what is on main, so the build should come before other work on memory.
Nothing of the fix is built yet. The examples were run on the compiler of 2026-12-26. It
accepts all the programs that this RFC refuses but two, `stake-in-a-cell` and
`record-for-another-contract`, which it doesn't support (P0300). It also accepts all that
this RFC accepts, but for `proof-about-stakes`: a tuple with a proof in it can't be given to
a generic function yet.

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

The exact type of a value is a logical value itself. Nobody writes it: `rec_of<T>` gets
that of `T`, as it gets `T`'s size today. Two exact types are equal when they are the same
declaration, or the same built-in form, at equal arguments. Whatever tells two types apart
counts: the parts of a tuple, the length of an array, the modes of a function pointer and
what it `needs`. A type argument is equal if its exact type is, a value if it is `===`, and
proofs always are.

A value there may be a variable, so `Ref<k, T>` for two lifetimes has two exact types,
unless the lifetimes are equal.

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
([RFC 0159](0159-type-levels.md)). The exact type is part of the record and holds the
values that stand as arguments in the type, so those have to be ordinary. A stake of the
Heap isn't, because it is made of records:

```proverb-loose
Holding<HeapStake, Heap, x>    // `x` holds records: no exact type
Grant<u64, a, FULL>            // `a` is an address: fine
Tag<HeapStake>                 // the type `HeapStake` is only a name here: fine
```

Only arguments count, not fields. A `Grant` is made of a `Holding` like the first line,
and it can still be stored. Without this limit a record could hold a value that holds that
record, and Lean's rules about levels forbid it for the same reason.

A generic function may need the exact type of its `T`, and its signature doesn't say
whether it does. So no type parameter of a function takes a type like the first line:

```proverb-loose
fn id<T>(x: T) -> T { x }
id<Holding<HeapStake, Heap, x>>(claim)
```

```text
error[P0336]: `Holding<HeapStake, Heap, x>` has an argument that holds typed records, so it can't be given to `id`
```

These work today and won't any more with such a claim:

- passing it to a generic function, as above,
- `?` on a `Result` of it, and any other method of `Option` or `Result`, which are generic
  functions,
- a closure that captures it, takes it or returns it, given to a generic function,
- implementing a trait for it that has default bodies, such as `PartialEq`.

These keep working: passing the claim to a function that names its type, putting it into
an `Option`, a `Result` or a struct and matching on that, and implementing a trait for it
that has no default bodies, as `foundation` does with `Fungible`. A function that is meant
for such claims takes the stake as a parameter, as `foundation::corp` does everywhere:
`fn g<S: Charter, K: Corp<Stake = S>, x: S>(h: Holding<S, K, x>)`.

The same list holds for code that is generic over the type of a value in the type, because
RFC 0159 lets such a parameter stand for the Heap's stakes too:

```proverb-loose
fn pass<C: Charter, a: Asset<C>, s: C>(held: Share<C, a, s>) -> Share<C, a, s> {
    id<Share<C, a, s>>(held)       // P0336: `s` may hold records
}
fn keep<A: Logical + Copy, v: A>(r: Right<A, v>) -> Box<Right<A, v>, Malloc> { .. }   // fine
```

`keep` says in its signature that it stores such a value, and that alone limits `A` to
ordinary types. Where only the body does, as in `pass`, the author limits the parameter
with a bound on any trait that isn't `Logical`. That is a rule of RFC 0159 already.

No call in std or `foundation`, in proofs too, gives such a type to a type parameter. That
was checked by listing the type arguments of every call when std is compiled.

A closure's type counts the stakes and other logical arguments that the closure mentions,
and not all of the function around it as today. Otherwise no function that is generic over
a stake could pass any closure on. It still counts every type parameter such as `T`, because
the check for endless instances ([RFC 0124](0124-growing-generic-calls.md)) goes by them.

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
    Name(Nat),                             // a declaration or a built-in form
    Apply(Box<ExactType>, Box<ExactType>), // one argument more
    Value(fn(Parts) -> A),                 // a value of any ordinary type `A`, as an argument
}
```

`Parts` is `()`, but inside a tuple type whose parts name each other. There it holds the
parts that are named, so the second part of `(n: Nat, Right<Nat, n>)` is `Right` with
`Nat` and the function `|n| n`. Only values are such functions, never a whole part.
All functions on a type without values are equal, so otherwise `Vec<(v: Void, S::Inside<{v}>)>`
would have one exact type for an `Inside` of `u32` and one of `u64`. An empty `Vec` still
owns memory, and how much depends on the type.

It has the constructors, recursor and injectivity of any inductive type, so the trusted
kernel learns nothing new. What is new and trusted is the function from a type to this
value. It has to give different values for different types, and Lean proves that of its
version, as it did for the key behind `TypeId`.

A type parameter brings up to four more hidden logical values, next to its snapshot type,
its model and its layout: the exact types of `T`, of `Snap<T>`, of `ModelOf<T>` and of the
`T` in a type of the logic such as `List<T>`. The last three can't be computed from the
first, because `Snap<usize>` is `Snap<u64>` on a 64-bit target and `usize` is not `u64`. A
use puts in only those that the function mentions.

### Models as arguments

The core knows a type of the logic only as what it is to proofs. That loses a difference
that the type checker makes. On a 64-bit target the models of these two are one type, and
each `Right` can still have functions, or an implementation, of its own
([RFC 0072](0072-model-heads.md): "go by the type as written"):

```proverb-loose
impl Right<ModelOf<Wrap<usize>>> { fn redeem(self) -> u32 { .. } }
impl Right<ModelOf<Wrap<u64>>>   { fn cancel(self) -> u32 { .. } }
```

The same goes for `ModelOf<Ptr<u32>>` and `ModelOf<Ptr<u64>>`, both an address to proofs.

So the core now keeps such an argument as the type checker has it, and compares it that
way (`core.type.logical`). It computes from it what proofs see and the exact type, so
nothing new is taken from elaboration on trust. Without a memory cell in between, no
program is known that gets a wrong type past the compiler here: the type checker refuses
it first.

## Rules

| Rule | Examples |
|---|---|
| `mach.model` | `litmus/machine/record-for-equal-numbers.accept.prvb`, `litmus/machine/claim-to-another-type.reject.prvb` |
| `mach.type` | `litmus/machine/record-for-equal-numbers.accept.prvb`, `litmus/machine/record-of-associated.accept.prvb`, `litmus/machine/closure-beside-a-stake.accept.prvb`, `litmus/machine/record-for-swapped-parts.reject.prvb`, `litmus/machine/record-for-another-number.reject.prvb`, `litmus/machine/record-of-none-for-another-pointer.reject.prvb`, `litmus/machine/record-for-another-contract.reject.prvb`, `litmus/machine/copyable-of-a-snapshot.reject.prvb`, `litmus/machine/claim-to-another-type.reject.prvb`, `litmus/machine/claim-to-another-number.reject.prvb` |
| `mach.type.records` | `litmus/machine/grant-in-a-cell.accept.prvb`, `litmus/machine/pair-in-generic-code.accept.prvb`, `litmus/machine/proof-about-stakes.accept.prvb`, `litmus/machine/stake-in-a-cell.reject.prvb` |
| `mach.type.arg` | `litmus/machine/grant-in-a-cell.accept.prvb`, `litmus/machine/claim-in-an-option.accept.prvb`, `litmus/machine/right-in-a-box.accept.prvb`, `litmus/machine/stake-in-a-cell.reject.prvb`, `litmus/machine/claim-to-a-generic-function.reject.prvb`, `litmus/machine/claim-with-question-mark.reject.prvb`, `litmus/machine/share-to-a-generic-function.reject.prvb`, `litmus/machine/claim-as-a-trait-argument.reject.prvb`, `litmus/machine/closure-over-a-claim.reject.prvb` |
| `core.type.logical` | `litmus/machine/right-through-two-bounds.accept.prvb`, `litmus/machine/right-to-a-snapshot.accept.prvb`, `litmus/machine/record-for-another-implementation.reject.prvb`, `litmus/machine/record-for-another-model.reject.prvb`, `litmus/machine/record-for-another-pointer-model.reject.prvb`, `litmus/machine/record-for-a-snapshot-of-a-tuple.reject.prvb`, `litmus/machine/record-for-a-model-in-a-tuple.reject.prvb` |
| `core.type.exact` | `litmus/machine/right-to-a-snapshot.accept.prvb`, `litmus/machine/right-in-a-box.accept.prvb`, `litmus/machine/stake-in-a-cell.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A type with a value among its arguments that holds, or may hold, a Heap stake is refused for a type parameter of a function (P0336). This is on top of what RFC 0159 refuses, whose rules stay as they are. |
| Contracts, logic and proofs | Fewer records are equal. A proof that two cells have one record now needs their types' logical arguments to be equal. |
| Ownership and permissions | A claim to a cell can't be traded for one that names another type. |
| Erasure and runtime behavior | None. The record and the exact type are erased. |
| Modules, compilation and caching | Up to three more hidden values for each type parameter whose record a function mentions. Expected cost: small, since only code that stores values mentions them. The build measures std's check before and after, and comes back to the owner if it is over 5%. Whether a trait takes such a type for `Self` depends on which of its members have default bodies, not on what is in them. |
| C interoperability | None. |
| Diagnostics | P0336 also names a type with an argument that holds records. A false equation of two records is P0312, as for any other. |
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

1. The Lean model: the value, its function, the proof that it keeps types apart, and the
   new hidden values of a type parameter. New test programs for the comparison.
2. The Rust kernel and the elaborator, then `pack_record` in `foundation/typed/typed.prvb`.
   This closes the hole for the two programs above.
3. std's check, with its time before and after. The examples of this RFC.
4. Models as arguments (`core.type.logical`), in Lean first. Until then its rejected
   examples stay accepted, recorded as known gaps.

`mach.type.arg` is checked before the core sees the program, so that its error is a plain
one. Until RFC 0159 is built, a call that gives `HeapStake` itself for a type parameter gets
P0300, as many do today.
