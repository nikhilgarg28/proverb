# The standard library

The crate `std` (`mod.std`), in Proverb. Its design is
[design/standard-library.md](../design/standard-library.md); which of its
names need no import is the table of `mod.prelude`.

## What is here

| Module | Holds |
|---|---|
| `option`, `result` | `Option` and `Result`, with the methods the specification uses |
| `class` | `Drop`. `Copy`, `Discard` and `Logical` are declared by `mod.std.builtin` |
| `cmp`, `clone` | The comparison traits and `Ordering`, and `Clone` (`gen.std`) |
| `logical` | `Model`, and the logic functions on `Nat` that the integer methods are stated with. `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `model`, `snap` and `final` are declared by `mod.std.builtin` |
| `lifetime` | Opaque `Lifetime`, shared `Ref`, borrowed `Alive`, copy reads and shared accessors |
| `ops` | `assert` |
| `partial` | Untagged slots, checked access and the `Partible` companion type |
| `test` | Consuming test reports, unit and Result conversions, and the Boolean `expect` helper |
| `prim` | The methods of the integer types, one file per type |
| `perm` | Checked `Charter` laws, opaque assets, and primitive deeds |
| `iter` | `Iterator::next` and the owning conversion `Consume::into_iter`, publicly re-exported as `std::IntoIterator` |
| `mem` | Opaque pointer observations, `replace` and `swap` |
| `alloc`, `vec`, `boxed`, `text`, `hash`, `fmt` | Nothing yet: a file that says what the module will declare |

`Ptr`, `size_of` and `align_of` in `mem` are declared by
`mod.std.builtin`. What the other modules will declare waits on the
questions in [issues/std-library-gaps.md](../issues/std-library-gaps.md);
until it is written, the compiler finds those names in their modules with
no declaration (`PLANNED` in `compiler/crates/resolve/src/names.rs`,
[issues/compiler-reads-std.md](../issues/compiler-reads-std.md)), so that
programs import them from where they will be.

## How it is written

- **Declarations first.** Each function is declared with the contract the
  specification gives it. Its body is `{ .. }` until the logic and a
  backend can check and build it (`mod.std.pending`). Where the
  specification states no contract yet, the declaration has none, and the
  gap is listed in the issue above: a missing contract promises less, and
  is never trusted.
- **Generated files.** `cargo xtask std` generates the `prim.prvb` module and
  the per-integer files used by loose-source tools from `prim/int.template`.
  Edit the template; `cargo xtask check` checks the generated files.
- **Built in.** Manifest builds load the embedded crate from `lib.prvb` and
  follow its module declarations. The primitive inherent implementations
  share the `std::prim` module. `proverb typecheck --std std` checks
  the on-disk library through the loose-source compatibility path.
- **Checked.** `cargo test -p proverb-types` parses, resolves and type
  checks the package, and fails on any error; `cargo test -p
  proverb-resolve` fails if a name of the prelude is missing.

Referenced std free functions and shared reference methods with implemented
source bodies enter the same elaboration and Core checks as user functions.
A declaration with a pending body cannot supply code.

```proverb
fn read_held(n: &u32) -> u32 {
    using r = n.lend();
    let value = r.get();
    prove(value === n);
    value
}
```

Shared lending captures the held value's model. The checked read and
accessor contracts relate the result to that model. The captured model
is erased together with the key and capability.

A helper that reads a reference writes `needs(&Alive(k))`. A lending scope
can supply that borrowed capability and consumes it during cleanup. The
reference can move through generic helpers and aggregates within the
scope. `r.deref()` yields a read-only place, including for a non-Copy
referent or a slice. An alias such as `let view = &r.deref();` borrows the
capability for as long as the alias is in scope. Both build profiles erase
the capability and key. Use
`proverb build --trust-report assumptions.json` to inspect the trusted
declarations used by the build. The [lifetime task](../issues/std-lifetime-build.md)
tracks the rest of the library.

`using mut r = place.lend_mut()` holds a mutable place exclusively.
`r.deref_mut()` yields a mutable place, and `r.freeze()` consumes the
exclusive reference and returns a shared one of the same lifetime.
The updated referent stays in the owner's storage. The checker forgets
stale facts about its original value. Scoped cleanup consumes `Alive(k)`
and establishes `Dead(k)` for the same key while the place is still held.
Pure logical functions can carry a proof of `Dead(k)` they receive. Owned
lending, reclaiming and returning a first-class death proof remain tracked
in the lifetime task.

The private lifetime carrier implements the checked `Charter` laws. A
live stake is exclusive, and ended stakes can coexist. The
library creates a live deed with `Deed::create` and uses `Deed::update`
with a proof that changing live to ended preserves validity in every frame.
The transition keeps the exact asset. The public `Lifetime`, `Alive`
and `Dead` interfaces still need to connect to this carrier.

`std::perm::Charter` lets a source implementation prove the laws of its
logical type, including `valid_empty`. Generic pure logical functions can
call those laws through a `Charter` bound. `Asset<R>` retains its carrier
type in logical signatures. An erased `logic fn` can take
`Deed<R>(asset, value)` by value or shared borrow, take it through `needs`,
and return owned deeds and checked logical results. A named result tuple
can give the asset for a returned deed and a proof about an earlier
logical result. Calls between these helpers carry the selected `Charter`
witness. Pass deed requirements explicitly using `# (..)`.

A deed helper can call `Deed::create(value, valid)` to obtain a fresh
asset and its owned deed. The validity proof uses the checked
`Charter` implementation for the value's type. `Deed::split(a, b, deed)` consumes a combined deed and returns its two
stakes. `Deed::join(first, second)` combines owned deeds from one
asset. `Deed::update(deed, value, frame)` consumes a deed and
returns the new stake when the frame proof checks.
`Deed::validate(&deed)` gives a validity proof for the stake.
`Deed::validate_two(&first, &second, distinct)` gives a validity proof
for the join of distinct borrowed stakes at one asset. A free
runtime function can call these operations and deed helpers in
statements and bindings, including in branches and loops. The lifetime
task tracks runtime snapshots and general permission wrappers. A
source permission step with only borrowed `Alive` requirements
erases at its call site. Its caller fixes each lifetime key
before looking for a permission of the exact type.

## Type/numeric reconciliation status

The integer template now states the finite-width contracts for signed and
unsigned shifts, counts, rotations, byte permutations and LE/BE/NE byte
conversion. Signed wrapping explicitly normalizes a Euclidean remainder;
it does not reuse truncating `%` on negative intermediates. Saturating
shifts are absent. `logical::count_finite` has an ordinary terminating
recursive definition used by the public population-count contracts; it is
not a trusted declaration. The Lean integer model independently executes
the accepted edge/width matrix. Source logical definitions and runtime
`{ .. }` bodies still await full core/proof checking.

On-disk generated size files use 64 bits and byte contracts use little
endian. Package loading specializes the exact shipped generated sources
from the same template for the selected width and endianness, preserving
file and declaration identity. A supplied library whose generated sources
have been edited retains its own declarations; no textual rewriting is
applied to arbitrary replacement code.

Option and Result now contain ordinary conditional comparison bodies, with
None before Some and Ok before Err independently of enum declaration order.
Frontend checks are not verification of these generic implementations.
Checked unbounded-arity tuple implementation generation and all generic
conversion pairs still require the generic-core/RFC 0003 streams. These
gaps remain open in the reconciliation task and std-library issue.

## Constructing a value in stages

`std::partial::Slot<T>` holds one payload. A slot has no runtime tag.
The checker needs evidence of `Empty` at `write`, and of `Full` at
`get`, `get_mut`, `take` and `finish`. A take transfers the value
and leaves the slot empty. A mutable borrow restores the full slot with
the final value of the borrow. An empty slot can end even if its payload
type is linear. A full linear slot still owes its payload.

`Partial<T>` names the associated representation of `Partible`.
The integer types, `bool`, `char`, `f32` and `f64` implement `Partible` with
one slot. The checker treats a float as an opaque bit pattern of its
declared width. It can prove that a conversion preserves the snapshot.
This gives no arithmetic or floating-point comparison laws.
For example, a call with `u32` meets both `T: Partible` and the more
specific `T: Partible<Partial = Slot<T>>` bound.

A generic function can use the bound directly when it knows neither the
representation nor the fields. A companion opened from a whole value is
full and contains that value. This example also works with linear inputs.

```proverb
use std::partial::{Partible, Partial, open, finish};

fn round<T: ?Discard + Partible>(x: T) -> (out: T)
    gives(@(out === x))
{
    let p = open<Partial<T>, T>(x);
    finish<Partial<T>, T>(p)
}
```

The same spelling works for a concrete leaf. For example,
`let mut x = u32::uninit();` creates an empty `Slot<u32>`. A named
opaque type such as `Ticket<u32>` uses one slot for the entire value.
A declared method named `uninit` takes precedence and retains its
visibility. Derived products call their generated constructor.

Within a generic function, `T::uninit()` creates a whole empty
`Partial<T>`. The checker can end it or replace it with another
companion, even if `T` is linear. After replacement the new value
determines what can be done with it.

```rust
use std::partial::{Partible, Partial, Slot};

pub fn vacant<T: ?Discard + Partible<Partial = Slot<T>>>() -> (p: Partial<T>)
    gives(@(matches!(p, Slot::Empty)))
{ T::uninit() }
```

The associated equality makes the slot operations available. The
postcondition is what lets the caller prove its first write is valid.

The bound alone says nothing about the contents of a `Partial<T>`
supplied by the caller. Finishing such an argument requires separate
evidence that it is full. Opening another value of the same type cannot
supply that evidence. Replacing `p` also replaces its snapshot.

Use the logical predicate `T::full(p)` to require this evidence at a
generic boundary. The caller proves each slot tag for a concrete
companion. A generic caller can pass on its own proof. The predicate
takes the companion's snapshot and does not test any bits at runtime.

```proverb
use std::partial::{Partible, Partial, finish};

pub fn close<T: ?Discard + Partible>(p: Partial<T>) -> T
    needs(@(T::full(p)))
{ finish<Partial<T>, T>(p) }
```

To lend an entire full companion, use `get<A, B>(&a)` or
`get_mut<A, B>(&mut a)`. The types are in the same order as `finish`.
A shared loan keeps the source readable. An exclusive loan prevents
overlapping access until it ends. Its final value determines the payload
of each original slot.

```proverb
use std::partial::{Slot, get_mut};

fn change() -> u32 {
    let mut slots = [Slot::Full(3u32); 2];
    {
        let values = &mut get_mut<[Slot<u32>; 2], [u32; 2]>(&mut slots);
        values[1] = 12;
    }
    slots[1].get()
}
```

The same functions work for an abstract `Partial<T>` opened from
`T: Partible` and for slices. In the slice case a single quantified
precondition covers the elements. After the loan ends, the caller can
read the updated slot at the original index.

```proverb
use std::partial::{Slot, get_mut};

fn change(s: &mut [Slot<u32>], i: usize) -> u32
    needs(@(i < s.len()),
          @(forall |k: Nat| k < s.len() ==> matches!(s[k], Slot::Full(_))))
    gives(@(final!(s).len() === s.len()),
          @(final!(s)[i] === Slot::Full(12)))
{
    {
        let values = &mut get_mut<[Slot<u32>], [u32]>(&mut s);
        values[i] = 12;
    }
    s[i].get()
}
```

An individual full slot can still lend its payload when its siblings
are empty. Borrowing the whole product requires every field to be
visible and full. A mutable loan cannot turn a whole value into a
companion in which the borrower could leave a hole.

The compiler expands the following derive into a companion product and
ordinary checked methods. The companion preserves each field's visibility.

```proverb
use std::partial::{Partible, Partial};

#[derive(Partible)]
pub struct Point { pub x: u32, pub y: u32 }

fn main() -> u32 {
    let mut p: Partial<Point> = Point::uninit();
    p.x.write(7);
    let v = p.x.get();
    p.y.write(v);
    let point = p.finish();
    point.y
}
```

Use `point.open()` for the reverse direction. Derivation supports
named fields, type parameters, tuples, small fixed arrays and other
derived products. A field declared as a type parameter `T` stores one
`Slot<T>`. A field declared as a local derived product `Pair<T>` stores
its companion `PartialPair<T>`.

A qualified field such as `pair: owner::Pair<T>` can use the public
companion in a child module file. If that module derives `Partible`
for a public pair with public fields `x` and `y`, the caller can write
`p.pair.x.write(6)` before initializing `p.pair.y`. Finishing the outer
product requires both writes. A private field anywhere along the
derived paths keeps the child product opaque across that boundary.
Use the qualified path directly in the field declaration. Import
aliases are outside this expansion.

The generated conversions have the product's visibility only if every
field is public. A private field keeps those methods private.

Use `std::partial::finish<A, B>(a)` or `std::partial::open<A, B>(b)` with
the partial type first in both directions. For example,
`finish<Partial<Point>, Point>(p)` calls the checked method above. These
forms support identical types, a single `Slot<B>` layer, a designated
product, a tuple or a fixed array. The one-layer functions also allow the
payload type alone. A user method called `finish` on an unrelated product
does not select a conversion. The compiler checks the proofs at each call.

A fixed array has one obligation per element. An ordinary array still
requires a valid initializer. The checked conversion below works in either
write order. Removing either write or taking one of the values before the
conversion leaves an obligation unsatisfied.

```proverb
use std::partial::{Partial, Slot, finish, open};

fn pair(x: u32, y: u32) -> [u32; 2] {
    let mut p: Partial<[u32; 2]> = [Slot::Empty; 2];
    p[1].write(y);
    p[0].write(x);
    finish<Partial<[u32; 2]>, [u32; 2]>(p)
}

fn reopen(xs: [u32; 2]) -> [Slot<u32>; 2] {
    open<[Slot<u32>; 2], [u32; 2]>(xs)
}
```

A tuple or fixed array can be written directly at the conversion site
or named by a local type alias without parameters.
For example, `finish<(Slot<u32>, bool), (u32, bool)>` checks the first
field and preserves the second unchanged. An empty array requires no
tag proof. Tuple and fixed array conversions consume their input
as one owned product. Each field or element can move exactly once,
including a linear value. A nested product must have a companion in the
same file. Imported array aliases, symbolic lengths and generic
structural bounds remain outside this expansion.

Indexing a partial array borrows just the selected component. Using the
same `Point` declaration, the following program returns 9. Replacing the
last read by `p[0].x.get()` or `p[1].y.get()` fails the proof of fullness.

```proverb
fn main() -> u32 {
    let mut p: Partial<[Point; 2]> = [Point::uninit(), Point::uninit()];
    p[1].x.write(7);
    p[1].x.get_mut() = 9;
    p[1].x.get()
}
```

For a fixed array field, the derived empty constructor gives a fact for
each index. When a call updates one element, the proof of
`List.get_modify` recovers the other elements' tags. Both the bounds proof
and the read after the write are checked. A field may be filled in any
order.

```proverb
use std::partial::{Partible, Partial, finish};

#[derive(Partible)]
pub struct Packet { pub data: [u32; 2] }

fn packet(first: u32, second: u32) -> Packet {
    let mut p: Partial<Packet> = Packet::uninit();
    p.data[1].write(second);
    p.data[0].write(first);
    finish<Partial<Packet>, Packet>(p)
}
```

This expansion emits a contract per leaf. The 1,024-node expansion budget
and depth limit of 32 protect the generator. Proof costs can become high
well before those limits. Use a standalone array of slots for larger
sparse construction. For a linear payload, `[Slot::Empty; 2]` constructs
two empty slots independently. At scope exit the checker needs proof
that every such slot is empty. Use `take` to consume a payload through
an index. The array stays whole and the slot becomes empty again.

With a generic capacity, a single proof covers the whole array. The
following function consumes every slot and transfers each payload once.
A call to `take` after the proof changes the array and invalidates it.

```proverb
use std::partial::{Slot, finish};

pub fn collect<T: ?Discard, const N: usize>(slots: [Slot<T>; N]) -> [T; N]
    needs(@(forall |j: Nat| j < N ==> matches!(slots[j], Slot::Full(_))))
{ finish<[Slot<T>; N], [T; N]>(slots) }
```

`open<[Slot<T>; N], [T; N]>(values)` goes in the other direction.
Both operations support zero capacity. This quantified rule covers one
layer of standard slots, including slots holding a whole record.

[An in-place builder for two slots](../perf/partial/in_place.prvb)
uses a single `push(&mut self, x)` and a checked step per index. Its
postconditions refer to the state after the borrow as `final!(self)`.
The first push proves that the other slot stays empty. The second
proves that the first slot keeps its value. After both pushes,
`complete` returns a whole array. This example uses a fixed capacity
and copyable elements.

[The quantified version](../perf/partial/quantified.prvb) uses one
indexed write for all positions. At `push`, every position below `len`
is full and every in-bounds position at or above `len` is empty. The
empty suffix permits the next write. The postcondition establishes the
new prefix and suffix and records the value at the written index. At
`complete`, the prefix covers every index. This example fixes the
capacity at four and requires copyable elements. The tag invariant
alone does not specify what values the earlier pushes wrote.

For a sequential build, use [`std::partial::Filling<T, N>`](partial/partial.prvb).
The length and the proofs belong to the builder. The caller supplies the
bound at each call. For example, this produces a whole array for any
capacity, including zero.

```proverb
use std::partial::Filling;

fn build<const N: usize>(x: u32) -> [u32; N] {
    let mut b: Filling<u32, N> = Filling::new();
    let mut value = x;
    while b.len < N gives(@(b.len === N)) {
        b.push(value);
        value = value.wrapping_add(1);
    }
    b.complete()
}
```

Use `b.get(i)` to borrow an element when `i < b.len`. A push requires
`b.len < N` and establishes the new length and the value at the index
just written. Completion consumes the builder and requires `b.len === N`.
Its contract relates each output element to the corresponding slot at
completion. The [linear example](../perf/partial/generic-filling.prvb)
also shows how to consume the result when elements cannot be discarded.

A fresh builder can go out of scope even if its element type is linear.
For a generic builder passed into a function, `needs(@(b.len === 0usize))`
and the builder's suffix proof show that every slot is empty. An unknown
length leaves a possible live payload. In that case, complete the array
and consume its elements or establish that the builder is empty.

For an owned array, [`std::partial::map`](partial/partial.prvb)
consumes the input in index order. Implement `MapStep<T, U>` with a
logical function `result` on models and a checked method `run` taking
ownership of a single `T`. The caller gets a `[U; N]` with
`out[j] === S::result(values[j])` at every in-bounds index. Neither
element type needs to be copyable or discardable. The step can read
its receiver. Its logical result depends only on the input model.

[The example](../perf/partial/checked-map.prvb) consumes two linear
tickets and proves both returned values. Inside the implementation,
`model!(values)` saves a logical snapshot before the move. The
unprocessed suffix of the source and the completed prefix of the
output both refer to that snapshot.
