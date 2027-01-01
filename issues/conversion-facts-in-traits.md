# A trait's logic can't name a relation between two types' bytes

- **Kind:** task
- **Status:** open
- **Closed by:** —
- **Blocks:** a library trait for conversions between two types
- **Rules:** `reprchange.image`

## Task

`foundation::mem::reinterprets<A, B>(x, y)` and its like (`takes`, `returns`,
`coerces`, `same_parts`) can be named in the contract of a generic function.
A trait's logical member that names one over the trait's own types is refused:

```
use foundation::mem::reinterprets;

trait Shown {
    logic fn p(x: Snap<Self>) -> @(reinterprets<Self, Self>(x, x));
}

fn main() {}
```

```
error[P0300]: the compiler does not support a logical type the proof checker does not represent yet
```

The same with a type argument, `trait Image<B>` and `reinterprets<Self, B>`,
or with an associated type. Such a trait is how a program would say once
that a type converts to another, and let generic code and the impls for arrays
and generic structs build on it.

An erased member with the fact in its `gives` is accepted as a declaration. An impl for a
generic struct that calls the member of its part is then refused with P0200, a cycle of permission calls.

## What a fix takes

`layout_size<Self>()` works in the same place. A trait's interface is an inductive type over
the snapshot types of the trait's parameters, and it takes what depends on the
type itself as hidden inputs: its layout, the size of a value, the sizes that
fit. The relations depend on two types, and no input carries them.

So an interface needs one more kind of hidden input, for each pair of types whose relation a member
names. The impl supplies it at its own types, and a caller with the bound
supplies that of its parameters. `build_interface` and the dictionaries of
`from_typed/logic.rs` change, and so do the scope of a generic declaration in the kernel
(`chapter13/kernel.rs`) and its Lean model. No rule about conversions changes.

This comes from reading the code. No fix was tried.

## Log

### 2027-01-01

Filed from a study of whether conversions could work through a trait.
