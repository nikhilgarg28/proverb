# Deriving implementations

## The problem

A user struct needs `Eq`, `Ord`, `Hash` and `Clone`, and writing them by
hand is tedious. In Proverb it is worse than tedious: each of these
interfaces has laws, so a hand-written implementation includes proofs (for
`Ord`, that the lexicographic order on the fields is a total order).

Proverb has no macros. So where do structural implementations come from?

## What other languages do

There are three families.

| Family | Languages | How a derivation is defined |
|---|---|---|
| Closed list | Swift (`Equatable`, `Hashable`, `Codable`), Haskell's built-in `deriving`, Go (comparison is built in) | By the compiler, for a fixed set of interfaces |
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

A derivable interface is then implemented once, by its author, for the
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
   it has to be specified for each interface on the list. With a structural
   representation the proof is an ordinary lemma about `Pair`, checked once.
2. **The language knows no interface by name.** That is the design rule
   elsewhere (`overview.rule.interfaces`).
3. **Users can make their own interfaces derivable**: a serializer, a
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

## Surface syntax

The declaration can look the same under either mechanism. Two candidates:

```
struct Point: Copy + Eq + Ord + Hash { x: i32, y: i32 }        // colon list

#[derive(Copy, Eq, Ord, Hash)]
struct Point { x: i32, y: i32 }                                // attribute
```

The colon list is how classes (`Copy`, `Logical`) are declared now. Its
weakness is that it does not distinguish "derived" from "implemented by
hand elsewhere"; the absence of an `impl` block is what triggers
derivation.

The attribute says outright that code is generated, and it is the form the
intended users already know. It is not a macro: the names in it are
interfaces with a `derive impl`, or classes. The language already has
attributes (`#[decreases(e)]`).

## Recommendation

Use the structural representation from the start, with the attribute
syntax.

The closed list looks cheaper and is not, once law proofs are counted: it
puts a proof generator in the compiler for each listed interface. The
structural mechanism is one feature, keeps the compiler ignorant of
library interfaces, and is where the closed-list languages ended up anyway.

What should be checked before committing: write `Eq`, `Ord` and `Hash` for
`Unit`, `Pair` and `Either` with their laws, and the `derive impl` for
each, as a study. If the transported law proofs are short, the design
holds.
