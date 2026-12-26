# RFC 0154: `measure`, the number a recursive logic fn counts down by

- **Status:** proposed
- **Issue:** issues/measure-of-a-value.md
- **Supersedes:** none

## Summary

RFCs 0031, 0108 and 0127 give each struct, enum and union a function from its
value to a natural number, so that a logic fn that walks a list or tree can show
that it ends. They call it `T::size`. This RFC calls it `T::measure`, and lets a
type have a function of that name of its own. It also changes which functions
`measure_by` takes and what an array counts, because the build of the accepted
rules met a problem with each. A build of these rules checks std and the examples
below, except the two of RFC 0127, which is not built.

## Motivation

`size` is a name that programs want. Under the accepted text this is an error, as
is a `size` method on a hash map or a window:

```proverb
struct File { bytes: u64 }

impl File {
    fn size(&self) -> u64 { self.bytes }   // P0219, under RFC 0031's rule
}
```

`size` also reads as the number of bytes, which `layout_size<T>()` is.

## Design

### The name

```proverb
#[decreases(Node::measure(n))]
logic fn values(n: Snap<Node>) -> List<Snap<u32>> {
    match n.next {
        None => List::Cons(n.value, List::Nil),
        Some(b) => {
            let node = Node::measure_eq(n);
            let some = Option::measure_eq_Some(b, |b| Box::measure_by(b, Node::measure));
            let less = Box::smaller(b, Node::measure);
            List::Cons(n.value, values(Box::value(b)))
        }
    }
}
```

| Before | Now |
|---|---|
| `T::size(x)` | `T::measure(x)` |
| `T::size_by(x, f, ..)` | `T::measure_by(x, f, ..)` |
| `T::size_eq(x, ..)` for a struct | `T::measure_eq(x, ..)` |
| `T::size_eq_V(..)` for a variant `V` | `T::measure_eq_V(..)` |

A logical struct has only the form with a name: `T::measure_eq_T(a, b)`, over the
fields it is built from.

### A type's own function wins

A type may declare a function with one of these names, and the name then means the
declared one:

```proverb
impl Room {
    fn measure(&self) -> u32 { self.width }
}

logic fn of_room(r: Snap<Room>) -> @(Room::measure_by(r) === 1) { Room::measure_eq(r) }
```

`T::measure` names, in this order:

1. a function in an `impl` block of `T` that may be named there,
2. a function of a trait that `T` implements and that is in scope there,
3. the compiler's.

A function that is private to another module is not in the way. Importing a trait
with a function `measure` can change what the name means, as it can for any name
that a trait gives. An enum variant named `measure` hides it too.

The compiler's equations are always about the compiler's number. `Room` above keeps
that number under `Room::measure_by(r)`, with no function to pass. A type that also
declares `measure_by` leaves the compiler's number without a name.

### Which functions `measure_by` takes

One for each type parameter that the type *counts*, in the order of the parameters.
A type counts a parameter when it stores values of it. `Box<T, A>` stores a `T` and
only names its allocator `A`, so it takes one:

```proverb
Box::measure_by(b, Node::measure)          // and not a second one for `Malloc`
```

The accepted rule asks for one per type parameter, so that a program would have to
make up a function on snapshots of `Malloc`. A pointer, a borrow, a function type, a
proof and a projection such as `<T as Iterator>::Item` count nothing.

`T::measure` exists where no function is needed, so also for a type whose parameters
are all uncounted.

Which parameters a type counts can depend on its private fields, as the rules for
`Snap` already do (RFC 0108). A library that starts to store values of a parameter it
only named changes how `measure_by` is called, which is a change of its interface.

### Arrays and slices

An array or a slice counts as the list of its elements. The accepted rule counts 0.

```proverb
struct Hold<T> { items: [T; 2] }

logic fn of_hold(h: Snap<Hold<u8>>, f: Snap<u8> -> Nat) -> @(0 < Hold::measure_by(h, f)) {
    let whole = Hold::measure_eq(h, f);
    _
}
```

`Hold` stores values of `T`, so `Hold::measure_by` takes a function for them. If an
array counted 0, it would never use that function.

A type that holds itself through an array still has no facts in proofs, as RFC 0108
says. This rule does not change that.

### The equations

A field that counts nothing does not appear in an equation. `Room::measure_eq(r)`
is `Room::measure_by(r) === 1`, and not `1 + 0`.

## Rules

| Rule | Examples |
|---|---|
| `types.logical.size` | `litmus/types-logical/size-equation.accept.prvb`, `litmus/types-logical/measure-of-its-own.accept.prvb`, `litmus/types-logical/measure-needs-functions.reject.prvb` |
| `types.snapshot.size` | `litmus/types-recursive/values-of-a-list.accept.prvb`, `litmus/types-recursive/measure-of-its-own.accept.prvb`, `litmus/types-recursive/measure-counts.accept.prvb`, `litmus/types-recursive/measure-equation-of-private-fields.reject.prvb`, `litmus/types-recursive/measure-without-its-function.reject.prvb` |
| `types.group.size` | `litmus/types-groups/literals-of-syntax.accept.prvb`, `litmus/types-groups/logical-group.accept.prvb` |

`types.group.size` only says what the measure is, so it has no example that is
refused.

The rules keep their identifiers. Five decided examples change:

- `types-logical/size-declared-by-source.reject.prvb` is replaced by
  `types-logical/measure-of-its-own.accept.prvb`, because the owner reversed what
  it says.
- `types-logical/size-equation.accept.prvb` returned the equation where `<` is
  promised. It names the equation now, and `_` finds the proof.
- `types-recursive/values-of-a-list.accept.prvb` read `snap!(list)` after `list` had
  moved. It takes the snapshot before.
- `types-groups/literals-of-syntax.accept.prvb` and
  `types-groups/logical-group.accept.prvb` change the names only.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The names above. P0219 is no longer reported for them. Adding a function called `measure` to a public type changes what its clients' `T::measure` means, like any new function that hides another. |
| Contracts, logic and proofs | `Vec::smaller(v, i, f, h)` takes the proof `h` that `i` is less than the length. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: the functions are logical. |
| Modules, compilation and caching | The compiler defines the measure of a type only in a program that names it. |
| C interoperability | None. |
| Diagnostics | `T::measure` on a type that needs functions is P0203. An equation over a private field is P0204. |
| Trust model and Lean model | None. Each measure is a definition by the type's induction principle, and its equations are proved. Both kernels check them. |

## Alternatives

- **Keep `size`, and let a type's own `size` win.** The compiler's function would be
  hidden on exactly the types that have a size of their own. `measure` is rarer.
- **Keep the error.** It takes a common name away from every program.
- **One function per type parameter.** One rule fewer to know, at the cost of a
  function without a use for each allocator and marker.

## Prior art

Lean generates `sizeOf` for each inductive type through a type class, and a user may
give another instance. Dafny compares values of inductive types with a built-in order
that has no name. Verus lets `decreases` take the value itself.

## Unresolved questions

None. [The issue](../../issues/measure-of-a-value.md) records what the owner decided and
what they are asked to confirm with this RFC.
