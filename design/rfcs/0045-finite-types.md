# RFC 0045: Finite types

- **Status:** accepted
- **Issue:** issues/finite-types.md
- **Supersedes:** none

## Summary

A struct, enum or union holds its runtime fields inline, so a value that
held a value of its own type inline would be infinitely large. Today
nothing rejects one: the type checker accepts `struct S { s: S }`, and
Core's class queries on it never end. This RFC adds
`types.decl.finite`: following the types a declaration holds inline never
leads back to it. The check runs once per package over the declarations,
including through associated types, with no instantiation and no depth
limit. Accepting it authorizes the check in the type checker (P0248), in
Core, and in both Lean models.

The owner chose the declaration-graph form (F1 (a)) on 2026-12-10. The
type checker's check has run against this RFC's examples, the type
checker's tests and std; nothing in std is rejected.

## Motivation

```
enum Chain { End, Link(u32, Chain) }
```

has no finite layout; every language with inline values rejects it.
Through an associated type the same cycle hides from a check that looks
only at written declarations:

```
trait Shape { type Out; }
struct Holder<T: Shape> { out: T::Out }
impl Shape for u8 { type Out = Holder<u8>; }
```

`Holder<u8>` holds `<u8 as Shape>::Out`, which is `Holder<u8>`. With
RFC 0044, definitions may grow (`type Out = Holder<Wrap<Wrap<T>>>`), so
checking each instantiation as it is met could go on forever; RFC 0044
also forbids a depth limit as a rule of the language.

## Design

A graph has a node per runtime struct, enum and union, and a node per
associated type of a trait. Its edges are the types held inline:

- A declaration has an edge to each declaration and associated type its
  runtime fields and payloads hold inline.
- A struct or enum `S<A..>` holds inline `S` and the arguments for the
  parameters `S` holds inline. Which parameters a declaration holds inline
  is computed to a fixed point over the declarations. So
  `Option<Ptr<Tree>>` reaches `Option` and not `Tree`, and `Pair<u8, Nested>`
  reaches `Nested`.
- Tuples, arrays and slices hold their parts inline. `Ptr<T>`, function
  types, logical fields and logical types hold nothing inline.
- `<X as Tr<B..>>::N` holds the node for `Tr::N` and every part of `X` and
  `B..` inline, since a definition may hold any part of them.
- `Tr::N` has an edge to what each implementation's definition of `N`
  holds inline, or the trait's default where the implementation takes it.

A declaration on a cycle is an error, P0248, reported at its name with
the cycle.

```
use std::mem::Ptr;
enum List { Nil, Cons(u32, Ptr<List>) }        // accepted
struct Boxed<T> { at: Ptr<T> }
struct Node { value: u32, children: Boxed<Node> } // accepted: Boxed holds T behind a pointer
trait Source { type Item; }
struct Peek<I: Source> { it: I, next: Option<I::Item> } // accepted unless some Item holds Peek
```

What is lost: a struct holding `T::Out` is rejected when any
implementation, anywhere in the package and its dependencies, defines
`Out` to hold that struct inline, even if the two never meet at one type.
Holding the value behind a pointer in that definition is the fix.

## Rules

| Rule | Examples |
|---|---|
| `types.decl.finite` | `litmus/types-finite/direct.reject.prvb`, `litmus/types-finite/behind-pointer.accept.prvb`, `litmus/types-finite/through-argument.reject.prvb`, `litmus/types-finite/pointer-argument.accept.prvb`, `litmus/types-finite/through-associated.reject.prvb`, `litmus/types-finite/associated-elsewhere.accept.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Infinite types become errors. An implementation's associated type that holds a struct inline can make that struct an error. |
| Contracts, logic and proofs | None: logical types, including recursive logical enums (RFC 0031), are inductive and not checked. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | Layouts and class queries are finite for every accepted type. |
| Modules, compilation and caching | One linear pass over declarations and associated-type definitions per package. |
| C interoperability | None. |
| Diagnostics | New P0248. |
| Trust model and Lean model | The Lean reference type checker and the Core model check the same graph. |

## Alternatives

- Check direct cycles over declarations and cycles through associated
  types at each instantiation, with a depth limit (Rust's approach for
  layout). Needs a depth limit, which RFC 0044 rules out.
- Forbid associated types in inline fields. Simplest, but rejects
  `Option<I::Item>` in `Peek`, which RFC 0044 accepts.

## Prior art

Rust rejects direct recursion (E0072) and reports cycles through
projections at layout time, after monomorphization. Haskell's data types
are boxed, so the question does not arise there.

## Unresolved questions

None: F1 in [issues/finite-types.md](../../issues/finite-types.md) is
decided. The owner accepted this RFC on 2026-12-10. Built in the type checker (P0248, `types/src/finite.rs`); the
Lean reference, the Core rule and the Lean Core model follow.
