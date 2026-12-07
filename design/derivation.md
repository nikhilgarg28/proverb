# Deriving implementations

- **Status:** accepted

## The problem

A user struct needs `Eq`, `Ord`, `Hash` and `Clone`, and writing them by
hand is tedious. In Proverb it is worse than tedious: each of these
traits has laws, so a hand-written implementation includes proofs (for
`Ord`, that the lexicographic order on the fields is a total order).

Where do structural implementations come from?

[RFC 0016](rfcs/0016-macros.md), a draft, proposes to retire the
`derive impl` form described below in favor of a derive macro whose
generated implementation goes through the shape. The shape itself, and
implementations written once for the shape types, are unchanged by it.

## What other languages do

There are three families.

| Family | Languages | How a derivation is defined |
|---|---|---|
| Closed list | Swift (`Equatable`, `Hashable`, `Codable`), Haskell's built-in `deriving`, Go (comparison is built in) | By the compiler, for a fixed set of traits |
| Macros | Rust (`#[derive]`), OCaml (ppx), Lean (deriving handlers) | By code that generates code |
| Structural representation | Haskell (`Generic`), Scala 3 (`derives` with `Mirror`), Zig and D (compile-time reflection) | By ordinary library code that works on the shape of a type |

The closed list tends not to last. Swift started there and added macros
later. Haskell started there and added `Generic`. The end state is either
macros or a structural representation.

## The structural representation

Every struct is, structurally, a product of its fields, and every enum a
sum of its variants. The compiler can expose that:

- For each type `T` that asks for it, a representation type `Rep<T>` built
  from a small fixed vocabulary: `Unit`, `Pair<A, B>`, `Either<A, B>`, and a
  wrapper carrying a field or variant name.
- Two conversions, `to_rep` and `from_rep`, with proofs that they are
  inverse.

A derivable trait is then implemented once, by its author, for the
vocabulary:

```
impl Ord for Unit { .. }
impl<A: Ord, B: Ord> Ord for Pair<A, B> { .. }        // lexicographic, with the law proofs
impl<A: Ord, B: Ord> Ord for Either<A, B> { .. }      // left before right, with the law proofs
```

and transported to any type whose representation implements it:

```
derive impl<T: Structure> Ord for T where Rep<T>: Ord {
    logic fn le(a, b) -> Prop { Rep<T>::le(to_rep(a), to_rep(b)) }
    ..                                                 // laws follow from the representation's
}
```

A `derive impl` is a blanket implementation that applies only to a type
that asks for it. Coherence is unaffected, because nothing is implemented
for a type that did not ask.

## Why this fits Proverb better than a closed list

1. **The proofs are written once, in the library.** With a closed list the
   compiler must generate, for every struct, a proof that its lexicographic
   order is transitive. That is proof generation inside the compiler, and
   it has to be specified for each trait on the list. With a structural
   representation the proof is an ordinary lemma about `Pair`, checked once.
2. **The language knows no trait by name.** That is the design rule
   elsewhere (`overview.rule.traits`).
3. **Users can make their own traits derivable**: a serializer, a
   printer, a hasher with a different scheme.

## What it costs

- **A new kind of implementation.** `derive impl` is a restricted blanket
  implementation, which the language otherwise does not have.
- **A fixed vocabulary of representation types** that the compiler must
  know, and generated conversions for each type.
- **Development builds are slower for derived code.** A derived comparison
  goes through generic code for pairs under dictionary passing. A release
  build specializes it away.
- **Error messages** mention `Pair<A, Pair<B, C>>` unless care is taken.

## The shape is a view, not a copy

Other languages with this mechanism convert a value into its
representation. Proverb cannot do that for a method that takes `&self`: the
representation of a borrowed `Point` would be a pair of references, and no
value contains a reference. So the shape of a value is reached through
accessors over the same memory, by `&` and by `&mut`, and built or taken
apart by value. The compiler defines the shape types and so can guarantee
that the view costs nothing.

## Models and their relations

`#[derive(Model)]` is not a `derive impl`: it declares a new logical type,
which a shape-based implementation cannot do. The compiler provides it.
`#[model(derive(..))]` then asks for derived relations on that type.

A derived runtime `PartialEq` has a contract to meet: it must return whether
the models are equivalent. When the model and its equivalence are derived
too, all three follow one shape and the contract holds. With a hand-written
model the derived comparison may disagree with it, and is rejected.

## How far it reaches

Serializing and deserializing both follow from a type's shape, with formats
as ordinary libraries; this is how the generic JSON libraries of Haskell
and Scala work. Two things it does not cover:

- **Per-field options**, such as a different name on the wire or a field to
  skip. They need a way to attach constants to a field in its shape. This
  is not designed.
- **Deserializing without copying**, which needs values that contain
  references.

It does not make new named types, new functions with new names, or embedded
languages, and it does not check a format string.

## Compile time

No macro is compiled or run, but the compiler resolves and, in a release
build, specializes nested generic code for each derived type. The
equivalent mechanisms in Haskell and Scala are known for slow compilation.
A development build passes dictionaries and does not specialize, which
compiles quickly and runs derived code more slowly.

## Surface

Classes and derived implementations are written in one attribute, as in
Rust ([RFC 0004](rfcs/0004-rust-spellings.md)). The compiler derives the
classes, `Copy`, `Logical` and `!Discard`; the other names go through the
shape:

```
#[derive(Copy, Model, PartialEq, Eq, Hash)]
#[model(derive(PartialEquiv, Equiv))]
struct Point { x: i32, y: i32 }
```

The names in it are traits with a
`derive impl`, or `Model`. The language already has attributes
(`#[decreases(e)]`).

## Decisions

| Decision | Reason |
|---|---|
| Derivation by structural representation, from the first version | The proofs of laws are written once, in the library, and the compiler knows no trait by name |
| The shape is a view over the same memory | No value contains a reference |
| `#[derive(Model)]` is provided by the compiler | It declares a type |
| Classes and derived traits in one `#[derive]` list | Rust's spelling ([RFC 0004](rfcs/0004-rust-spellings.md)), which first kept classes after a colon; the compiler derives the classes and the shape gives the rest |

## Not done

- The shape types' accessors and their layout guarantee are not written out.
- Constants attached to fields, for per-field options.
- No derived implementation has been written in full with its law proofs.
