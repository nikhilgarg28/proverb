# RFC 0162: A generic type is `Copy` where its fields are

- **Status:** proposed
- **Issue:** issues/copy-for-generic-types.md
- **Supersedes:** none

## Summary

`#[derive(Copy)]` on a generic type means that the type is `Copy` for exactly the arguments at which all its fields
are. The standard `Option` and `Result` derive it, so an `Option<u32>` can be used twice, and an `Option<Box<T>>`
is still moved.

## Motivation

```proverb-loose
fn twice(m: Option<u32>) -> (Option<u32>, Option<u32>) { (m, m) }     // P0310 today: `m` was moved
```

`types.class.copy` asks that all fields of a `Copy` type are `Copy`. The type checker asks it once, at the
declaration, so `enum Option<T> { Some(T), None }` can't derive `Copy` at all, whatever it is used for. A program
has to take an `Option<u32>` apart and build it again to use it twice.

Everything else depends on the arguments already. Tuples and arrays do. `Discard` does, by
`types.class.discard.param`. And the core calls a type `Copy` when it is "declared `Copy`" with "fields or payloads
[that] are Copy at its arguments" ([chapter 13](../../spec/13-core.md)). No record decides that `Copy` in source should
differ.

RFC 0158 needs the rule too. It lets asm code load an `Option<Ptr<T>>` as an address, from a place whose type
has to be `Copy`.

A union has the rule in the core and not in the type checker. So the compiler accepts a `Slot<Name>` that is used
twice and then reports an error of its own (P0907, `copy-generic-union.reject`).

## Design

**The declaration.** `derive(Copy)` is refused where a field can't be `Copy` for any arguments, such as a
`Box<T>` or a permission. A field of the type `T` is fine, without `T: Copy`:

```proverb-loose
#[derive(Copy)] enum Maybe<T: ?Discard> { Just(T), Nothing }          // fine
#[derive(Copy)] struct Tagged<T> { value: T, name: Name }             // P0215 if `Name` is not `Copy`
```

**A use.** `Maybe<u32>` is `Copy`, and `Maybe<Name>` is moved, as if `Maybe` did not derive it. A linear argument
gives a linear type, as before, because a linear type is never `Copy`.

**Generic code.** It knows what its bounds say. `Option<T>` is `Copy` in a body with `T: Copy`, and not in one
without, even if every caller passes a `u32`. The same goes for an associated type, which is `Copy` where its trait
declares it `type Item: Copy`, or a bound says `Item = u32`.

**Permissions.** An `Option<Abort>` is allowed and is moved, like the `Abort` in it.

**Logical fields.** They hold nothing and don't count, so a `Ref<k, T>` stays `Copy` for every `T`, with its
`ModelOf<T>`.

**`drop`.** A type that derives `Copy` has no `drop` of its own. RFC 0049 lets `Option` and `Result` derive `Drop`,
which drops their fields. A type may derive both: where it is `Copy` there is nothing to drop.

**Opting in.** A type without the derive is moved for all arguments. The author decides, because adding a field
that is not `Copy` later would break callers. So an iterator over numbers can stay a value that is moved.

**std.** `Option` and `Result` derive it. No other type of std changes.

## Rules

| Rule | Examples |
|---|---|
| `types.class.copy.param` | `litmus/types-class/copy-generic-uses.accept.prvb`, `litmus/types-class/copy-generic-moves.accept.prvb`, `litmus/types-class/copy-generic-argument.reject.prvb`, `litmus/types-class/copy-generic-parameter.reject.prvb`, `litmus/types-class/copy-generic-linear.reject.prvb`, `litmus/types-class/copy-generic-field.reject.prvb`, `litmus/types-class/copy-generic-associated.accept.prvb`, `litmus/types-class/copy-generic-associated.reject.prvb`, `litmus/types-class/copy-generic-bound.accept.prvb`, `litmus/types-class/copy-generic-bound.reject.prvb`, `litmus/types-class/copy-generic-equality.accept.prvb`, `litmus/types-class/copy-generic-logical-field.accept.prvb`, `litmus/types-class/copy-generic-permission.reject.prvb`, `litmus/types-class/copy-generic-union.accept.prvb`, `litmus/types-class/copy-generic-union.reject.prvb`, `litmus/types-class/copy-generic-own-drop.reject.prvb` |

The end of [chapter 162](../../spec/162-proposed-copy-for-generic-types.md) lists four rules that change with it. A
type that derives both `Copy` and `Drop` gets its example with the build of RFC 0049, which has to come first.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Whether an instance is `Copy` depends on its private fields too, as `Discard` does. Changing a private `Ptr<T>` to a `T` can break a caller |
| Contracts, logic and proofs | None. A copy has the same snapshot as its source, as today |
| Ownership and permissions | More values may be used twice. Permissions and linear values are never among them |
| Erasure and runtime behavior | A copy is the same bytes as a move, and a `Copy` type runs nothing at its end |
| Modules, compilation and caching | The checker looks at a type's arguments where it now reads one flag. The build measures it |
| C interoperability | None |
| Diagnostics | P0215 only for a field that can't be `Copy` for any arguments. P0310 stays for a value used after a move |
| Trust model and Lean model | None. The core has this rule already, in Lean and in Rust, for unions too |

Programs that are accepted stay accepted. A trial build with `Option` and `Result` changed checks all of std. Of the
2,485 programs in `litmus/`, 2,484 have the same result. The other one has an `Option` of an associated type. The
trial took that for `Copy`, which the core refused. `copy-generic-associated.reject` is the example for it.

## Alternatives

- **Require `T: Copy` on the declaration**, as for `struct Pair<T: Copy>`. It works today and rules out
  `Option<Box<T>>`, so `Option` can't use it.
- **Make every type `Copy` whose fields are**, without a derive. Then adding a private field can break callers, and
  a token that must not be used twice needs a mark against it.
- **A separate implementation with bounds**, `impl<T: Copy> Copy for Option<T>`. `types.class.derive.compiler` says
  that no implementation of a class is written, and the bounds would only repeat what the fields say.

## Prior art

Rust's `#[derive(Copy)]` puts `T: Copy` on every parameter, also on one that no field holds by value, as in
`struct Id<T> { at: Ptr<T> }`. Here the fields decide, so `Id<T>` is `Copy` for every `T`. Swift writes
the condition out, in an extension of `Optional` that makes it `Copyable` where `Wrapped` is.

## Unresolved questions

None.
