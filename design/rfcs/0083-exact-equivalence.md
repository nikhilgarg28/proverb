# RFC 0083: `ExactEquiv`, types whose `==` is `===`

- **Status:** draft
- **Issue:** issues/exact-equivalence.md
- **Supersedes:** none (replaces the unmerged RFC 0075 draft of PR #253,
  whose number is taken by the accepted wrapping-conversions RFC 0075)

## Summary

Add a logical trait `std::logical::ExactEquiv: Equiv`. Its one member is
a proof that, on the type, the type's equivalence `==` and sameness `===`
are the same relation:

```
#[attr(Lang { item: "logic.exact_equiv" })]
pub trait ExactEquiv: Equiv {
    logic fn exact(a: Self, b: Self) -> @(a == b <==> a === b);
}
```

Proof search reads a known fact `a == b` at a type with this evidence as
the fact `a === b` (and `!(a == b)` as `!(a === b)`), and proves a goal
`a == b` from a proof of `a === b`. Each such step is an application of
the member, so every fact search adds this way has a name a user can
write. `rewrite` is unchanged: it still takes only `===` and `<==>`, and
std adds the helper `std::logical::exact(h)` to turn `h: @(a == b)` into
`@(a === b)` for it.

std implements `ExactEquiv` for `Nat`, `Int`, `bool`, `()`, tuples of up
to 12 exact components, `List<T>` for exact `T`, and the models of
`Option<T>` and `Result<T, E>` and of `char` and the integer types. A
model derive asks for it on a structural model:
`#[model(derive(PartialEquiv, Equiv, ExactEquiv))]`. Floats do not
implement it.

Accepting this RFC authorizes the trait, the search rule
`logic.hole.exact`, the std implementations and the derive. It changes no
existing decision: `==` still permits no substitution by itself
(`logic.eq`), and a relation that compares a subset of fields stays a
valid `Equiv`. Nothing here has been run; the examples are paper
examples with the outcomes this RFC proposes.

## Motivation

`==` in logic is the type's own relation (`logic.eq.equiv`), and only
`===` substitutes. That is right for a set kept as a sorted list, or a
record compared by key. But most types compare every field, and for
them the two relations coincide. Today nothing says so, so a proof that
has `a == b` cannot use it as `a === b`:

```
#[derive(Model, PartialEq, Eq, Clone, Copy)]
#[model(derive(PartialEquiv, Equiv))]
struct Point { x: u32, y: u32 }

fn needs_same(a: Point, b: Point) needs(@(a === b)) {}

fn f(a: Point, b: Point) {
    if a == b {
        needs_same(a, b)    // rejected today: P0312, no fact proves a === b
    }
}
```

The branch knows `a == b`, which is the derived relation
`a.x == b.x && a.y == b.y`. The relation is a logic fn, closed outside
its module (RFC 0063, `logic.search.bodies`), so search cannot open it,
and even open it would give only the field equations, never `a === b`.
Generic code has it worse: under `T: Equiv`, `a == b` is a call through
evidence that no one can ever open (`logic.unfold.generic`).

The same gap shows up whenever a runtime comparison's result is used in
a contract: `PartialEq::eq` gives `r <==> self == other`, so any later
proof that needs the values to be the same has to be told so by hand.

## Design

### The trait and its law

```
use std::logical::{PartialEquiv, Equiv, ExactEquiv};

// the law: on this type, == and === are one relation
pub trait ExactEquiv: Equiv {
    logic fn exact(a: Self, b: Self) -> @(a == b <==> a === b);
}
```

The law is a member, a proof the kernel checks like any other logic fn
body. It is not a marker the compiler recognizes by the shape of the
relation. An implementation that cannot prove it is rejected with the
ordinary error for an unproved goal.

The supertrait is `Equiv`, so that the two relations coincide both ways.
Its reverse direction, `a === b ==> a == b`, is reflexivity, which
`Equiv` already promises; the member states both directions so that each
has a name (`Equiv` has no member that names reflexivity today).

```
// accept: a structural relation on exact fields
#[derive(Logical, Copy, PartialEquiv, Equiv, ExactEquiv)]
struct P { x: Nat, y: Nat }

// reject: equivalence by key alone cannot prove exactness
#[derive(Logical, Copy)]
struct Rec { key: Nat, note: Nat }
impl PartialEquiv for Rec { logic fn equiv(a: Rec, b: Rec) -> Prop { a.key === b.key } }
impl Equiv for Rec {}
impl ExactEquiv for Rec {
    logic fn exact(a: Rec, b: Rec) -> @(a == b <==> a === b) { _ }   // P0312
}
```

### What search does with it (`logic.hole.exact`)

The standing rule is that knowledge the compiler can use goes into
search as built-in reading rules over the facts, not as lemmas search
looks up. This RFC adds one rule to the fact reading of
`logic.hole.fact`. Let `T` be a type with `ExactEquiv` evidence at the
hole: a concrete implementation found by the trait solver, or a bound
in scope (directly or through a supertrait).

1. A fact `a == b` at `T` is also the fact `a === b`, by
   `T::exact(a, b)`'s left-to-right half. The new fact is read again
   like any other, so an equation between constructor values gives its
   fields' equations (`logic.hole.fact`) and `linear` sees equal atoms.
2. A fact `!(a == b)` at `T` is also the fact `!(a === b)`. (The
   converse, `!(a === b)` from `!(a == b)`, is already a consequence of
   `Equiv` and is not part of this RFC.)
3. A goal `a == b` at `T` is also proved by a proof of the goal
   `a === b`, through the right-to-left half.

Each rule is applied once per fact or goal: rule 1 produces a `===`
fact, which none of the rules reads again, so they cannot loop. The
evidence lookup is one solver query per type, cached like every other.
A `==` at a type without the evidence is read as today.

```
logic fn pair(a: (Nat, Nat), b: (Nat, Nat), h: @(a == b)) -> @(a === b) { _ }   // accept
logic fn gen<T: ExactEquiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }      // accept
logic fn weak<T: Equiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }          // reject: P0312
```

And the motivating program, once `Point`'s model derives `ExactEquiv`:

```
#[derive(Model, PartialEq, Eq, Clone, Copy)]
#[model(derive(PartialEquiv, Equiv, ExactEquiv))]
struct Point { x: u32, y: u32 }

fn f(a: Point, b: Point) {
    if a == b { needs_same(a, b) }    // accept: the branch fact a == b reads as a === b
}
```

### Rewriting

`rewrite t => u` keeps needing a proof of `t === u` or `t <==> u`
(`logic.rewrite`). Without `using`, that proof is a hole, so under
`logic.hole.exact` a rewrite along a known `a == b` at an exact type just
works. To name the step, std adds a helper, an ordinary checked logic fn
whose own body is found by the same rule:

```
pub logic fn exact<T: ExactEquiv, a: T, b: T>(h: @(a == b)) -> @(a === b) { _ }

logic fn use_it<T: ExactEquiv>(a: T, b: T, p: T -> Prop,
                               h: @(a == b), pa: @(p(a))) -> @(p(b)) {
    rewrite a => b using exact(h);   // or with no `using`: the hole finds it
    pa
}
```

### Which std types implement it

| Type | Implements | Why |
|---|---|---|
| `Nat`, `Int`, `bool` | yes | their `==` is kernel equality |
| `()`, tuples up to 12 | when every component does | componentwise relation, generated with the existing tuple impls |
| `List<T>` | when `T` does | `list_equiv` is elementwise; proved by induction on the list |
| `ModelOf<Option<T>>`, `ModelOf<Result<T, E>>` | when the payloads' models do | variant and payload |
| models of the integer types and of `char` | yes | their models are `Nat`/`Int` values |
| `f32`, `f64` | no | IEEE `==` relates `0.0` and `-0.0`, whose models differ, and is not reflexive at NaN (RFC 0060), so the model is not even `Equiv` |
| `Total<F>` (RFC 0060) | yes, once floats are built | its relation is totalOrder equality on the bits, and its model is the bits |

### Derive

`#[model(derive(.., ExactEquiv))]` on a runtime type and
`#[derive(.., ExactEquiv)]` on a logical type ask for the implementation
on a structural relation. Derives go through macros (decided 12-10), so
the derive is a macro that writes the impl and its proof, in the type's
module, where the derived `equiv` can be opened. It requires every
compared component's type to implement `ExactEquiv`; a hand-written
relation gets no derive, its author writes the impl and the proof.

### Runtime code

No runtime trait is added. Generic runtime code that needs the fact
states the bound on the model:

```
fn same<T: Eq>(a: &T, b: &T) -> (r: bool)
    where ModelOf<T>: ExactEquiv
    gives(@(r ==> a === b))
{ a == b }
```

## Rules

| Rule | Examples |
|---|---|
| `gen.std.exact-equiv` | `litmus/gen-exact-equiv/key-only.reject.prvb`, `litmus/gen-exact-equiv/struct-derive.accept.prvb`, `litmus/gen-exact-equiv/float-not-exact.reject.prvb` |
| `logic.hole.exact` | `litmus/gen-exact-equiv/tuple-fact.accept.prvb`, `litmus/gen-exact-equiv/generic-bound.accept.prvb`, `litmus/gen-exact-equiv/generic-equiv-only.reject.prvb`, `litmus/gen-exact-equiv/goal-equiv.accept.prvb`, `litmus/gen-exact-equiv/runtime-branch.accept.prvb` |
| `gen.std.exact-equiv.helper` | `litmus/gen-exact-equiv/rewrite-helper.accept.prvb`, `litmus/gen-exact-equiv/rewrite-equiv.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One new logical trait and lang item `logic.exact_equiv`. `PartialEq`/`Eq` are unchanged and do not imply it. |
| Contracts, logic and proofs | `==` still permits no substitution by itself; the member and the helper convert explicitly, search converts by `logic.hole.exact`. |
| RFC 0063 sealing | The relation stays closed. The law is the public face of a closed `equiv`: callers outside the module, and every generic caller, get sameness without opening the body. The impl's proof is written in the module that may open it. |
| Floats (RFC 0060) | `f32`/`f64` cannot implement it; `Total<F>` can. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | Logical only; erased. Runtime `==` still calls `eq`. |
| Modules, compilation and caching | One solver query per `==` type at a hole, cached. The law is checked once, at the impl (std: once at toolchain build). |
| C interoperability | None. |
| Diagnostics | A failed law is the usual P0312 at the member; a missing impl where a bound needs it is P0225. |
| Trust model and Lean model | No axiom, no Core primitive. The search rule is new search behavior and goes into the Lean search model before the compiler. |

## Alternatives

- **A marker with a compiler-checked shape** (the RFC 0075 draft, PR
  #253). The compiler would accept `impl ExactEquiv for T {}` when it
  recognizes the relation as structural. That is a second, syntactic
  checker beside the kernel, and the fact it adds has no name.
- **Only one direction** (`a == b ==> a === b`), with reflexivity taken
  from `Equiv`. Smaller, but `Equiv`'s reflexivity is not nameable today,
  so goal rule 3 would rest on something users cannot write.
- **Supertrait `PartialEquiv`.** Allows exact relations that are not
  reflexive; no real type wants one (floats fail on `±0` anyway), and
  then `==` and `===` would not coincide.
- **Let `rewrite` take `==` at exact types.** Saves writing `exact(..)`,
  at the cost of a second meaning for `rewrite`.
- **Keep today's design.** Users pass `@(a == b ==> a === b)` by hand.

## Prior art

Rust's `Eq` and `StructuralPartialEq` (the latter gates constant
patterns on derived structural equality) say nothing usable in proofs.
Lean's `DecidableEq`/`LawfulBEq` is the closest: `LawfulBEq` states
`(a == b) = true → a = b` and `a == a`, and simp uses it to turn `==`
into `=`. This RFC is the same idea, with the relation in `Prop`.

## Unresolved questions

Decisions D1-D7 in [the issue](../../issues/exact-equivalence.md); the
text follows each recommendation. Implementation sequence after
acceptance: trait and std impls (with their proofs) first; then the
search rule in the Lean search model with differential tests; then the
compiler's search; then the derive macro. Verified by the examples in
the Rules table and the existing `logic-hole` and `gen-std` suites.
