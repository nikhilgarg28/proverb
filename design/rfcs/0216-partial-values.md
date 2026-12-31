# RFC 0216: Partial values

- **Status:** accepted
- **Issue:** issues/accept-partial-values.md
- **Supersedes:** none

## Summary

A program can create storage without writing to it, fill it in any order, prove
which parts are filled, and then use it as an ordinary value, at no cost at run
time. A partial value is an ordinary value with a `Slot` at each leaf.
`#[derive(Partible)]` declares the partial form of a struct. `finish` turns a full
one into the struct without running code.

The owner called this design ready for implementation on 2026-12-30, and accepted
this text the same day, with a trusted function in place of a rule of the core. The
core gets no new rule for conversions. `std` gets one trusted fact about `Slot`, for
the conversions of RFC 0187, which is a draft of its own
([PR 994](https://github.com/nikhilgarg28/proverb/pull/994)) and brings chapter 111
with it. Nothing here has been built, and the examples have only been parsed.

## Motivation

```proverb-loose
fn squares(n: usize) -> u32 needs(@(n <= 4096)) {
    let mut a = [0u32; 4096];       // writes 16 KiB
    // .. fill a[0..n], then read only those
}
```

If `n` is 10, almost all of the time goes into writing zeros that nobody reads. A
compiler can't remove them, since it doesn't know that nobody does. C leaves the
array uninitialized, and trusts the programmer. In Proverb the proofs are already
there: each read needs one that the element was written.

The same holds for a struct that several functions fill in, for a value built in
place in a `Box`, and for reading from a file into a `Vec`'s unused capacity.

## Design

### What a program looks like

```proverb-loose
use std::partial::{Partible, Partial, finish};

#[derive(Partible)]
struct Point { x: u32, y: u64 }
// declares: struct PointPartial { x: Slot<u32>, y: Slot<u64> }

fn make() -> Point {
    let mut p = Point::uninit();
    p.y.write(3);
    p.x.write(4);
    finish(p)                       // refused if a field was not written
}

fn array() -> u32 {
    let mut a: [Slot<u32>; 4096] = [Slot::Uninit; 4096];   // no store
    a[73].write(5);
    a[73].get()                     // a[74].get() would be refused
}
```

A slot can also be assigned: `p.x = Slot::Init(4)`. `p.x = 4` is not a form, since
it would hide a change of type and be ambiguous where `T` is itself a `Slot`.

An array is not filled from the front only. Its slots are independent, so a proof
can say that every even one is `Init`. For the common case the library has
`Filling<T, N>`, which owns an array of slots and a length, with `push` and
`finish`. It adds no rule.

### Which fields are filled piece by piece

A field whose type is `Partible` is replaced by its partial type, so an outer
struct can be filled field by field at any depth. Any other field is one slot: an
enum has no parts that exist before its variant is chosen, and a type with a
destructor must be whole when that runs. So is a tuple. The compiler orders the parts
of a tuple in memory by their types (`layout.order`), and `(Slot<u8>, Slot<bool>)`
gets another order than `(u8, bool)`. A struct has the same problem, which is why
its partial form takes the order of the original (`partial.derive.layout`).

A struct with a private field can't have a partial form if the struct itself is
visible in more places. Whoever fills all fields makes the struct, and if the
private field has no bytes, there is nothing to fill. Such a type is one slot in the
types that contain it.

The choice is made where the struct is declared. An implementation of `Partible`
belongs to the package of the type or of the trait, so it is always in view there.
If a type gains `Partible` later, the partial types that contain it change. That
is a change of its interface, like any implementation that others can see.

### How `finish` works

RFC 0187 lets a program change the type of a value when it proves that the new
type reads the same bytes and keeps every obligation. It has five steps for such
proofs, and none of them looks into a `Slot`. This RFC adds the missing fact, as a
trusted function in `std` that is erased and only gives proofs (`partial.slot.convert`):

> A `Slot<T>` that is `Init(x)` has the bytes and the obligations of `x`.

The core needs no conversion rule for that. The function is erased, like
`never_wraps` of `std::sync`, and only gives proofs. The compiler has to learn three
things about layouts:

- a `Slot<T>` has the size and the alignment of `T`, also for a `T` that is not known
  yet (`partial.slot.layout`);
- a derived partial struct has the layout of its original (`partial.derive.layout`);
- in the conversion of an array, a proof that two element types have equal size and
  alignment counts, where today they are computed and an unknown one is refused.

RFC 0187 has to give these, which are on the list of its pull request:

- a `T` that is not `Send`;
- an exclusive loan that needs no reading for every value, since a partial value has
  one only where it is full: the value at the start and a proof that writing two
  different values leaves two different owners are enough;
- the conversion of a struct that owns something, as long as it has no `Drop` of its
  own, since a partial struct can hold a slot of a `Box`;
- a view of a slice that keeps the number of its elements. Today erasure works the
  length out from the two element types, which would be wrong for `Slot<[u8; 3]>`.
  Until then `finish` works on arrays and not on slices.

`finish` itself is not trusted: it works for
every `Partible` type, so trusting it would be trusting each implementation.

From this fact and the steps for fields and elements follow the conversions for structs
and arrays of any length, without a loop. From RFC 0187's rules for loans
and owners follow those for `&`, `&mut` and `Box`. So `finish` is a
library function, and an implementation of `Partible` by hand has to prove its
conversion. For a derived one the compiler supplies one fact, that the two structs
have one layout.

Going from `T` to `Partial<T>` always works by value and through `&`. Through `&mut`
it doesn't (`partial.finish.mut`), since a loan has to map back whatever the
borrower leaves (`reprchange.write`). The borrower could empty a slot, and the owner
would still take the value for a whole `T`.

### When filling stops halfway

`values.drop.union` and `ops.union` let a union be dropped where its variant is
known, and `Uninit` drops as nothing, whatever `T` is. Where
`T` is `Discard` and has no destructor in it, the variant need not be known. A partial struct is
let go field by field in the same way (`partial.drop`), also when it holds a value
with a destructor, which then runs. It can't be declared `!Discard`, as another
struct with such fields must be: that would be an obligation of its own, which
`finish` could not carry over to the original.

### What becomes trusted

- The function `slot_image` in `std`, with a proof in Lean from the way that a union
  without a run-time tag is laid out.
- That the compiler gives a derived partial struct the layout of its original,
  which matters once the compiler is free to reorder fields. Without
  `partial.derive.layout` two structs with the same fields convert only when both
  have `#[repr(C)]`.

The heap needs nothing new. `Grant<Partial<T>, ..>` is the permission to a partly
built object.

### A vector's unused capacity

`v.spare()` lends it as slots, and `commit(k)` makes the first `k` of them elements.
It does not allocate, so it can't fail. Making room first is a function of its own
in the library, `v.reserve(n)`, which takes the allocator and can fail like `push`.

## Rules

| Rule | Examples |
|---|---|
| `partial.slot` | `litmus/partial/slot-get-mut.accept.prvb`, `litmus/partial/slot-in-slot.reject.prvb`, `litmus/partial/slot-written-twice.reject.prvb`, `litmus/partial/slot.accept.prvb`, `litmus/partial/slot.reject.prvb` |
| `partial.slot.discard` | `litmus/partial/drop-plain.accept.prvb`, `litmus/partial/slot-discard.accept.prvb`, `litmus/partial/slot-discard.reject.prvb`, `litmus/partial/slot-linear.reject.prvb` |
| `partial.slot.layout` | `litmus/partial/slot-size.accept.prvb`, `litmus/partial/slot-size.reject.prvb` |
| `partial.slot.repeat` | `litmus/partial/array-of-structs.accept.prvb`, `litmus/partial/drop-array.accept.prvb`, `litmus/partial/finish-empty.accept.prvb`, `litmus/partial/repeat.accept.prvb`, `litmus/partial/repeat.reject.prvb` |
| `partial.slot.convert` | `litmus/partial/finish-array.accept.prvb`, `litmus/partial/finish-array.reject.prvb` |
| `partial.trait` | `litmus/partial/generic.accept.prvb`, `litmus/partial/generic.reject.prvb` |
| `partial.trait.std` | `litmus/partial/generic.accept.prvb`, `litmus/partial/no-implementation.reject.prvb`, `litmus/partial/tuple.reject.prvb` |
| `partial.trait.array` | `litmus/partial/array-of-structs.accept.prvb`, `litmus/partial/array-of-structs.reject.prvb` |
| `partial.derive` | `litmus/partial/derive-with-enum-field.accept.prvb`, `litmus/partial/nested.accept.prvb`, `litmus/partial/nested.reject.prvb` |
| `partial.derive.reject` | `litmus/partial/derive-on-enum.reject.prvb`, `litmus/partial/derive-with-drop.reject.prvb`, `litmus/partial/derive-with-enum-field.accept.prvb`, `litmus/partial/derive-with-proof.reject.prvb`, `litmus/partial/private-field.reject.prvb` |
| `partial.derive.layout` | `litmus/partial/finish-borrowed.accept.prvb`, `litmus/partial/lookalike.reject.prvb` |
| `partial.drop` | `litmus/partial/drop-array.accept.prvb`, `litmus/partial/drop-plain.accept.prvb`, `litmus/partial/drop.accept.prvb`, `litmus/partial/drop.reject.prvb`, `litmus/partial/repeat.accept.prvb`, `litmus/partial/slot-linear.reject.prvb` |
| `partial.finish` | `litmus/partial/finish-array.accept.prvb`, `litmus/partial/finish-array.reject.prvb`, `litmus/partial/finish-borrowed.accept.prvb`, `litmus/partial/finish-box.accept.prvb`, `litmus/partial/finish-empty.accept.prvb`, `litmus/partial/finish-slice.accept.prvb`, `litmus/partial/finish.accept.prvb`, `litmus/partial/finish.reject.prvb` |
| `partial.finish.mut` | `litmus/partial/finish-borrowed.accept.prvb`, `litmus/partial/open-borrowed.reject.prvb` |
| `partial.spare` | `litmus/partial/spare-left.reject.prvb`, `litmus/partial/spare-not-ended.reject.prvb`, `litmus/partial/spare.accept.prvb`, `litmus/partial/spare.reject.prvb` |

That no store is made can't be shown by an example that is accepted or rejected.
The build tests it on the generated code.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One new trait, a derive that declares a type, and a type alias |
| Contracts, logic and proofs | A function can take `&mut PointPartial` and promise which fields it fills. Proofs about many elements depend on the speed of proofs about arrays (RFC 0214) |
| Ownership and permissions | A slot that is `Init` holds what its value holds. `Slot<T>` is `Discard` exactly where `T` is `Discard` and letting it go runs no destructor. Nothing can be lost: a slot whose variant isn't known can't be dropped unless the slot is `Discard` |
| Erasure and runtime behavior | Which variant a slot is exists in proofs only. No flag, no store for `Uninit`, no code for a conversion |
| Modules, compilation and caching | `SPartial` changes when `S` changes, or when a field's type gains or loses `Partible` |
| C interoperability | None |
| Diagnostics | A `finish` that is refused names the fields that were not written |
| Trust model and Lean model | One trusted function of `std` about `Slot`, proved in Lean, and the layout of a derived type |

## Alternatives

- **The fact about `Slot` as a step in the core.** The first text had it so. The
  same fact is trusted either way, and a function in `std` adds no conversion rule
  to the core.
- **`reinterpret` without a proof.** It would read slots that were never filled.
- **A special `finish` in the core**, as built in
  [PR 233](https://github.com/nikhilgarg28/proverb/pull/233). It is a second
  mechanism beside RFC 0187 for the same thing, with its own relation between types.
- **A permission for each field**, with the value untyped until it is whole. This
  is closest to what the machine does, but each function that helps to build a
  value would have to list the permissions of the fields.
- **Only `Slot`, without the derive.** Arrays would work. A struct would need its
  partial form written by hand, which could not be converted, since nothing says
  that the two have one layout.
- **Zero everything and trust the optimizer.** It removes the stores only where it
  can see that all elements are written before they are read.

## Prior art

Rust's [MaybeUninit](https://doc.rust-lang.org/std/mem/union.MaybeUninit.html) is
the same union, with `unsafe` in place of the proofs, and has no partial form of a
struct. [`Vec::spare_capacity_mut`](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.spare_capacity_mut)
lends unused capacity as here, and `set_len` is its unsafe `commit`.

## Unresolved questions

Whether `Filling` should also come in a form that borrows a `&mut [Slot<T>]`, so
that one helper serves arrays, fields and spare capacity, is a question about the
library that a later pull request can settle. It blocks nothing.
