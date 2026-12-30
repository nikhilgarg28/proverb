# Implement a trait for a type that has no value in proofs

- **Kind:** design
- **Status:** closed
- **Closed by:** PR #1037
- **Blocks:** traits for structs with a function field
- **Rules:** `core.check.trait`, `types.snapshot.recursive`

## Problem

```proverb
trait Count { fn count(&self) -> u32; }

struct Run { run: fn(u32) -> u32 }
impl Count for Run { fn count(&self) -> u32 { 4 } }
```

This ends in P0907, an internal error, although the trait states nothing about
its receiver. The same happens for a type that contains itself in an array, for
two types that contain each other, and for a type that holds one of these. It
also happens for a trait with no logic members. A type that contains itself
through `Box` or `Vec` works since RFC 0108.

The logical interface of a trait takes the model type of the type that
implements it. These types have none. Both kernels write a marker there that
has no type, so the check of the implementation fails.

## Question

| Option | What it means |
|---|---|
| (a) Give each such type a stand-in in the logic | The compiler declares a named type with one constructor that takes a `Nat`. It is used only where the type itself is an argument, as in a trait's interface. No proposition can speak about a value of it, so P0291 stays. No new assumption: it is an ordinary declaration. Both kernels change. Recommended |
| (b) Leave out the interface when the trait has no logic members | Smaller. A trait with a logic member still can't be implemented for such a type, and the kernels get a second form of evidence |
| (c) Give function pointers a value in proofs | Solves structs with a function field only, and is worth doing for its own sake |

## Log

### 2026-12-26, build of RFC 0108

Found by the work on concurrency, with a struct that holds a list node. That
case works since the build of RFC 0108's third step, which has a test for it.

### 2026-12-26, design of concurrency

`Lazy<T>` in std is to keep a plain `fn() -> T` in a field and implement the
trait that says which types a `static` may have. So the case of a function
field has a use, and it isn't urgent: nothing is built before RFC 0134 is
accepted. The other two shapes have no known use there.

### 2026-12-30, built

The owner chose option (a) on 2026-12-29. It is built with `Nat` itself as the
stand-in, in place of a new named type, so nothing new is declared.
