# RFC 0083: `ExactEquiv`, types whose `==` is `===`

- **Status:** proposed
- **Issue:** issues/exact-equivalence.md
- **Supersedes:** none

## Summary

Add a logical trait `std::logical::ExactEquiv: Equiv` whose one member
proves that the type's equivalence implies sameness, and give `Equiv` a
member that names its reflexivity. Together they say that on the type
`==` and `===` are the same relation. This is Lean's split: `LawfulBEq`
(`eq_of_beq`) extends `ReflBEq` (`rfl`).

```
#[attr(Lang { item: "logic.equiv" })]
pub trait Equiv: PartialEquiv {
    logic fn refl(a: Self) -> @(a == a);                 // new member
}

#[attr(Lang { item: "logic.exact_equiv" })]
pub trait ExactEquiv: Equiv {
    logic fn exact(a: Self, b: Self, h: @(a == b)) -> @(a === b);
}
```

Proof search reads a known fact `a == b` at a type with `ExactEquiv`
evidence as the fact `a === b`, and, through `refl`, proves a goal
`a == b` at an `Equiv` type from a proof of `a === b`. Each such step is
an application of a member, so every fact search adds this way has a
name a user can write. `rewrite` is unchanged: it still takes only `===` and `<==>`, and
std adds the helper `std::logical::exact(h)` to turn `h: @(a == b)` into
`@(a === b)` for it.

std implements `ExactEquiv` for `Nat`, `Int`, `bool`, `()`, tuples of up
to 12 exact components, `List<T>` for exact `T`, and the models of
`Option<T>` and `Result<T, E>` and of `char` and the integer types. A
model derive asks for it on a structural model:
`#[model(derive(PartialEquiv, Equiv, ExactEquiv))]`. Floats do not
implement it.

Accepting this RFC authorizes the trait, the `refl` member of `Equiv`
(so every `Equiv` implementation proves it), the search rule
`logic.hole.exact`, the std implementations and the derive. It changes no
existing decision: `==` still permits no substitution by itself
(`logic.eq`), and a relation that compares a subset of fields stays a
valid `Equiv`. It replaces the unmerged RFC 0075 draft of PR #253 (that
number belongs to the wrapping-conversions RFC). Nothing here has been run; the examples are paper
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
        needs_same(a, b)    // rejected today: no fact proves a === b
    }
}
```

The branch knows `a == b`, which is the derived relation
`a.x == b.x && a.y == b.y`. The relation is a logic fn, closed outside
its module (RFC 0063, accepted 2026-12-12 but not yet merged to main: PR #191; this RFC depends on it), so search cannot open it,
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

pub trait Equiv: PartialEquiv {
    logic fn refl(a: Self) -> @(a == a);
}
// the law: on this type, == implies ===; with refl, they are one relation
pub trait ExactEquiv: Equiv {
    logic fn exact(a: Self, b: Self, h: @(a == b)) -> @(a === b);
}
```

The law is a member, a proof the kernel checks like any other logic fn
body. It is not a marker the compiler recognizes by the shape of the
relation. An implementation that cannot prove it is rejected with the
ordinary error for an unproved goal.

The supertrait is `Equiv` (decided, D1), so that the two relations
coincide both ways. The reverse direction, `a === b ==> a == b`, is
`refl` and substitution. `Equiv` has had no member: its reflexivity was
promised by the compiler's check of the relation's shape and had no name.
The new `refl` member names it and makes it a checked proof (D2). The
same shape check still stands for `PartialEquiv`'s symmetry and
transitivity; that is left to a later RFC.

Every `Equiv` implementation now writes `refl`. For std's and derived
relations the body is a hole that evaluation closes; a hand-written one
is usually the same:

```
impl Equiv for Rec { logic fn refl(a: Rec) -> @(a == a) { _ } }
```

```
// accept: a structural relation on exact fields
#[derive(Logical, Copy, PartialEquiv, Equiv, ExactEquiv)]
struct P { x: Nat, y: Nat }

// reject: equivalence by key alone cannot prove exactness
#[derive(Logical, Copy)]
struct Rec { key: Nat, note: Nat }
impl PartialEquiv for Rec { logic fn equiv(a: Rec, b: Rec) -> Prop { a.key === b.key } }
impl Equiv for Rec { logic fn refl(a: Rec) -> @(a == a) { _ } }
impl ExactEquiv for Rec {
    logic fn exact(a: Rec, b: Rec, h: @(a == b)) -> @(a === b) { _ }   // P0312
}
```

### What search does with it (`logic.hole.exact`)

The standing rule is that knowledge the compiler can use goes into
search as built-in reading rules over the facts, not as lemmas search
looks up. This RFC adds four rules to the fact reading of `logic.hole.fact`. They
apply to every *known* fact in the sense of that rule (a part of a `&&`
fact, the conclusion of a `==>` fact whose premise is known, a side
decided in a case split, and so on), not only to facts written in scope;
a `p ==> a == b` fact yields `a === b` once `p` is known. Evidence for a
trait at a type `T` means a concrete implementation found by the trait
solver, or a bound in scope (directly or through a supertrait). Elaboration
runs after type checking, so `T` is fully known when evidence is looked
up.

At a type `T` with `ExactEquiv` evidence:

1. A fact `a == b` is also the fact `a === b`, by `T::exact(a, b, h)`.
   The new fact is read again like any other, so an equation between
   constructor values gives its fields' equations (`logic.hole.fact`)
   and `linear` sees equal atoms.
2. A fact `!(a === b)` is also the fact `!(a == b)` (by `exact`, the
   contrapositive).

At a type `T` with `Equiv` evidence (so also at every exact type):

3. A goal `a == b` is also proved by a proof of the goal `a === b`, by
   substituting along it in `T::refl(a)`.
4. A fact `!(a == b)` is also the fact `!(a === b)` (by `refl`, the
   contrapositive).

A fact or goal one of these rules produces is not read by these rules
again, so they cannot loop. A `===` fact that rule 1 produces is still
read by the other rules of `logic.hole.fact`: its constructor reading
gives field equations (`===`), which these rules never take as input.
The rules run in the fact-closure step of `logic.hole`, before `compute`
and `linear`, and again in each case of a split. Cost: one cached
evidence query per `==` type, one derived fact per `==` fact, and for
rule 3 one extra alternative per `==` goal. The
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
| `Nat`, `Int`, `bool` | yes | their `==` is kernel equality. The models of the integer types and of `char` are `Nat` or `Int` (`types.logical.model`, `text.char`), so these impls cover them; there is no separate impl |
| bounded integers (`Nat32`, ..) | yes | their `==` is fixed to `===` (`types.logical` in chapter 2) |
| `()`, tuples up to 12 | when every component does | componentwise; written by the existing tuple generator (`cargo xtask std`) |
| `List<T>` | when `T` does | `list_equiv` is elementwise; proved by a recursive lemma on the list |
| `ModelOf<Option<T>>`, `ModelOf<Result<T, E>>` | when the payloads' models do | variant and payload |
| `f32`, `f64` | no | today the float model is opaque (`gen.std`), so nothing could prove the law. Under RFC 0060 the model is the IEEE value and `==` is IEEE equality, which relates `0.0` and `-0.0` (different models) and is not reflexive at NaN, so it is not even `Equiv` |
| `Total<F>` (RFC 0060) | yes, once floats are built | its relation is totalOrder equality on the bits and its model is the bits. RFC 0060's `Equiv` impl for it gains `refl` like every other |

The headers state the model bounds the relations use:

```
impl<T: ?Discard + Eq> ExactEquiv for ModelOf<Option<T>> where ModelOf<T>: ExactEquiv { .. }
impl<T: ?Discard + Eq, E: ?Discard + Eq> ExactEquiv for ModelOf<Result<T, E>>
    where ModelOf<T>: ExactEquiv, ModelOf<E>: ExactEquiv { .. }
impl<T: ExactEquiv> ExactEquiv for List<T> { .. }
impl<A0: ?Discard + ExactEquiv, A1: ?Discard + ExactEquiv> ExactEquiv for (A0, A1) { .. }
```

### How the proofs are written

Search stays as it is apart from the four rules: it does not split an
enum variable into cases, does not induct, and does not see a closed
`equiv` body. So `refl` and `exact` bodies are written proofs, not bare
holes. Each opens the relation with a rewrite to its unfolding (allowed
in the relation's own module under RFC 0063) and matches on the operands,
so that `logic.match.refine` puts constructors in place and the
constructor reading of `logic.hole.fact` closes each case. For
`Option`'s model:

```
impl<T: ?Discard + Eq> Equiv for ModelOf<Option<T>> {
    logic fn refl(a: Self) -> @(a == a) {
        rewrite (a == a) => unfold!(a == a);   // spelling of the unfolding per RFC 0046/0063
        match a {
            None => _,
            Some(x) => _,     // goal x == x at ModelOf<T>: rule 3, from x === x
        }
    }
}
impl<T: ?Discard + Eq> ExactEquiv for ModelOf<Option<T>> where ModelOf<T>: ExactEquiv {
    logic fn exact(a: Self, b: Self, h: @(a == b)) -> @(a === b) {
        rewrite (a == b) => unfold!(a == b);   // h now reads as the match
        match a {
            None => match b { None => _, Some(_) => _ },      // second arm: h is False
            Some(x) => match b {
                None => _,                                    // h is False
                Some(y) => _,  // h: x == y; rule 1 gives x === y; the fields' equation proves Some(x) === Some(y)
            },
        }
    }
}
```

`List<T>`'s proofs are one recursive lemma each (`#[decreases(a)]`),
matching both lists and using the tail's case. A tuple's are a single
`match` on both operands. Each proof is checked once, when std is
checked at toolchain build.

### Derive

`#[model(derive(.., ExactEquiv))]` on a runtime type and
`#[derive(.., ExactEquiv)]` on a logical type ask for the implementation
on a structural relation (`gen.derive.exact-equiv`, extending `gen.derive.model.relations`).
Derives go through macros (decided 12-10, D6 here), so the derive is a
macro that writes the impl and its proof, in the type's module. The
`Equiv` derive now writes `refl` the same way. For a struct the output
is:

```
impl ExactEquiv for P {
    logic fn exact(a: P, b: P, h: @(a == b)) -> @(a === b) {
        rewrite (a == b) => unfold!(a == b);         // h: a.x == b.x && a.y == b.y
        match a { P { x: x1, y: y1 } => match b { P { x: x2, y: y2 } => _ } }
    }
}
```

An enum's output matches both operands variant by variant, as for
`Option` above. The derive requires every compared component's type to
implement `ExactEquiv`, and reports a missing one at the derive (P0225).
A hand-written relation gets no derive; its author writes the impl and
the proof.

### Migration of existing `Equiv` implementations

Adding `refl` makes every `impl Equiv for X {}` incomplete (P0225, "is
missing `refl`"). The build migrates every site in the same change:

| Site | Change |
|---|---|
| `std/logical/mod.prvb` (`Nat`, `Int`, `bool`, `List<T>`) | write `refl`; the scalars' body is `_` (evaluation) |
| `std/tuple/tuple.prvb` (generated) | the generator in `compiler/xtask/src/stdgen.rs` writes `refl` and `exact` |
| `std/option/option.prvb`, `std/result/result.prvb` | write `refl` as above |
| builtin carriers with no source (`Seq`, `Set`, the bounded integers; `mod.std.builtin`) | their builtin declaration supplies `refl` as a checked term, like their `equiv` |
| derived relations (e.g. `litmus/types-class/structural-enum.accept.prvb`) | the derive macro writes `refl`; outcomes unchanged |
| compiler tests writing `impl Equiv for X {}` (`compiler/crates/types/tests/type_decisions.rs`, `tests/ui/relation-laws`) | add `refl`, or expect "is missing `refl`" |

The shape check of reflexivity (`Law::Reflexive` and the `Equiv` law in
`crates/types/src/founded.rs`) is retired, because `refl` now proves
it. Its message "cannot establish `Equiv`" goes away; a relation that is
not reflexive is instead rejected at its `refl` body (P0312). The shape
check of `PartialEquiv`'s symmetry and transitivity stays until the
companion RFC replaces it.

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
| `gen.std.logical.refl` | `litmus/gen-exact-equiv/refl-missing.reject.prvb`, `litmus/gen-exact-equiv/refl-written.accept.prvb`, `litmus/gen-exact-equiv/goal-equiv.accept.prvb` |
| `gen.std.exact-equiv` | `litmus/gen-exact-equiv/key-only.reject.prvb`, `litmus/gen-exact-equiv/float-not-exact.reject.prvb`, `litmus/gen-exact-equiv/option-model.accept.prvb`, `litmus/gen-exact-equiv/list.accept.prvb` |
| `gen.derive.exact-equiv` | `litmus/gen-exact-equiv/struct-derive.accept.prvb`, `litmus/gen-exact-equiv/derive-inexact-field.reject.prvb` |
| `logic.hole.exact` | `litmus/gen-exact-equiv/tuple-fact.accept.prvb`, `litmus/gen-exact-equiv/generic-bound.accept.prvb`, `litmus/gen-exact-equiv/generic-equiv-only.reject.prvb`, `litmus/gen-exact-equiv/goal-equiv.accept.prvb`, `litmus/gen-exact-equiv/runtime-branch.accept.prvb`, `litmus/gen-exact-equiv/rewrite-equiv.reject.prvb` |
| `gen.std.exact-equiv.helper` | `litmus/gen-exact-equiv/rewrite-helper.accept.prvb`, `litmus/gen-exact-equiv/helper-needs-exact.reject.prvb` |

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
| Diagnostics | A failed law is the usual P0312 at the member; a missing impl where a bound needs it, or a missing `refl`, is P0225. The reflexivity shape check's "cannot establish `Equiv`" is retired. |
| Trust model and Lean model | No axiom, no Core primitive. The search rule is new search behavior and goes into the Lean search model before the compiler. |

## Alternatives

- **A marker with a compiler-checked shape** (the RFC 0075 draft, PR
  #253). The compiler would accept `impl ExactEquiv for T {}` when it
  recognizes the relation as structural. That is a second, syntactic
  checker beside the kernel, and the fact it adds has no name.
- **One `<==>` member on `ExactEquiv`**, leaving `Equiv` without
  members. Fewer changes, but `Equiv`'s reflexivity stays unnamed, and
  rules 3 and 4 would not apply at types that are only `Equiv`. (D2:
  owner chose Lean's split instead.)
- **Supertrait `PartialEquiv`.** Strictly more general: admits exact
  relations that are not reflexive. No std type needs that (floats fail
  on `±0` anyway), and Lean has no such class. (D1: owner chose `Equiv`.)
- **Let `rewrite` take `==` at exact types.** Saves writing `exact(..)`,
  at the cost of a second meaning for `rewrite`.
- **Keep today's design.** Users pass `@(a == b ==> a === b)` by hand.

## Prior art

Rust's `Eq` and `StructuralPartialEq` (the latter gates constant
patterns on derived structural equality) say nothing usable in proofs.
Lean 4 core is the model followed here. Its `==` is `BEq`, a `Bool`
function. `ReflBEq` has the member `rfl : a == a`; `LawfulBEq extends
ReflBEq` adds `eq_of_beq : a == b → a = b`; `PartialEquivBEq` (`symm`,
`trans`) and `EquivBEq extends PartialEquivBEq, ReflBEq` sit beside them
(`src/Init/Core.lean`, `src/Init/Data/BEq.lean`). Lean's simplifier
uses `LawfulBEq` to turn `==` into `=`. This RFC is the same structure,
with the relation in `Prop`.

## Unresolved questions

None. The owner decided D1-D7 on 2026-12-19 (see
[the issue](../../issues/exact-equivalence.md) and the linked decision
records); the text follows each decision. Acceptance of the RFC as a
whole is the owner's.

A companion RFC (equivalence-laws thread) proposes `symm` and `trans`
members for `PartialEquiv` and reuses `Equiv::refl` exactly as defined
here; together they would retire the shape check of relations.

Implementation sequence after acceptance: `Equiv::refl` and
`ExactEquiv` with every std impl and its proof; then the search rules
in the Lean search model with differential tests; then the compiler's
search; then the derive macro. Verified by the examples in the Rules
table and the existing `logic-hole` and `gen-std` suites.
