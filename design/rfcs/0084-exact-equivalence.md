# RFC 0084: The equivalence laws as checked members, and `ExactEquiv`

- **Status:** proposed
- **Issue:** issues/exact-equivalence.md
- **Supersedes:** none

## Summary

The laws of Proverb's logical equivalence become logic members whose
bodies the kernel checks, following Lean 4 core's split, and a new trait
`ExactEquiv` states that a type's `==` is `===`:

```
#[attr(Lang { item: "logic.partial_equiv" })]
pub trait PartialEquiv: Logical {
    logic fn equiv(a: Self, b: Self) -> Prop;
    logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a);                              // new
    logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c);   // new
}

#[attr(Lang { item: "logic.equiv" })]
pub trait Equiv: PartialEquiv {
    logic fn refl(a: Self) -> @(a == a);                                                     // new
}

#[attr(Lang { item: "logic.exact_equiv" })]
pub trait ExactEquiv: Equiv {                                                                // new
    logic fn exact(a: Self, b: Self, h: @(a == b)) -> @(a === b);
}
```

These are Lean's `PartialEquivBEq` (`symm`, `trans`), `ReflBEq` (`rfl`)
and `LawfulBEq` (`eq_of_beq`), with the relation in `Prop`.

Accepting this RFC authorizes:

- the four members, which every implementation defines and proves,
  std's included;
- deleting the check of a relation's laws by the form of its body, in
  `compiler/crates/types/src/founded.rs` and its mirror in
  `lean/Reference/Check.lean`, and the exemption of std from it;
- the trait `ExactEquiv`, its std implementations and the helper
  `std::logical::exact(h)`;
- derives that write every member's proof;
- six built-in reading rules in proof search (`logic.hole.laws`): four
  from `refl` and `exact`, two from `symm` and `trans`. Each applies a
  member, so every fact search adds has a name a user can write.

`==` still permits no substitution by itself (`logic.eq`), and a
relation that compares only some fields stays a valid `Equiv`. It
carries out owner decision 8 ("checked normally") and replaces
M1-404's "one check of the laws by form", which no RFC decided. It was drafted as RFC 0083 and renumbered when main took 0083 (the
Phantom module RFC). It replaces the unmerged RFC 0075 draft of PR #253 (that number belongs to
the wrapping-conversions RFC) and the equivalence-laws draft of PR #296, which
the thread "Kernel-check equivalence relation laws" wrote and which
the owner asked to fold in here. It depends on RFC 0063 (accepted
2026-12-12, PR #191 not yet merged) and on M1 (#270) for the Lean typer
reference. Nothing here has been run except the probes in Motivation;
the examples are paper examples with the outcomes this RFC proposes.

## Motivation

### The laws are promised, not proved

`gen.std.logical` says `PartialEquiv` is symmetric and transitive and
`Equiv` is reflexive. Nothing proves it. Since PR #254 (12-14), a
written relation is accepted only if its body is one expression of a
fixed form: `true`, `false`, `a === b`, `a.f == b.f`, `&&`, or a
`match` on both operands; std is skipped. Nothing reads the laws
either, so they are promises no one can use. Probed on #270's compiler:

```
logic fn refl<T: Copy + Equiv>(x: T) -> @(x == x) { _ }                      // P0312
logic fn sym<T: Copy + PartialEquiv>(x: T, y: T, h: @(x == y)) -> @(y == x) { _ }   // P0312
logic fn refl_pair(x: (Nat, Nat)) -> @(x == x) { _ }                         // P0312
```

and the form check rejects relations whose laws hold, such as
`(a.key == b.key)` in parentheses or a relation through a helper fn
(both P0225), and cannot express `logic.eq.equiv`'s own example, a set
kept as a sorted list. No unsound program was found: the check is
conservative and nothing consumes the laws. But it is a second,
syntactic checker beside the kernel that TRUST.md does not list, and
this RFC's search rules are about to consume the laws.

### `==` that is `===` cannot be used as `===`

Most types compare every field, and for them `==` and `===` coincide.
Nothing says so, so a proof that has `a == b` cannot use it as `a === b`:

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

The relation is a logic fn, closed outside its module (RFC 0063), so
search cannot open it, and even open it gives only the field equations.
Under `T: Equiv`, `a == b` is a call through evidence that nothing can
open (`logic.unfold.generic`).

## Design

### The members

Every implementation defines every member of its trait (no defaults,
E2); a missing one is P0225 ("is missing `symm`"), as for any trait
member. A body that does not prove its law is P0312 at that member. Any
relation can now be written, as long as its author can prove its laws:
through a helper fn, in parentheses, by induction with a recursive
lemma, or by calling a component's member.

```
#[derive(Logical, Copy)]
struct Rec { key: Nat, note: Nat }
impl PartialEquiv for Rec {
    logic fn equiv(a: Rec, b: Rec) -> Prop { a.key === b.key }
    logic fn symm(a: Rec, b: Rec, h: @(a == b)) -> @(b == a) {
        rewrite (a == b) => unfold!(Self::equiv(a, b));   // h: a.key === b.key
        rewrite (b == a) => unfold!(Self::equiv(b, a));   // goal: b.key === a.key
        _
    }
    logic fn trans(a: Rec, b: Rec, c: Rec, h1: @(a == b), h2: @(b == c)) -> @(a == c) {
        rewrite (a == b) => unfold!(Self::equiv(a, b));
        rewrite (b == c) => unfold!(Self::equiv(b, c));
        rewrite (a == c) => unfold!(Self::equiv(a, c));
        _
    }
}
impl Equiv for Rec {
    logic fn refl(a: Rec) -> @(a == a) {
        rewrite (a == a) => unfold!(Self::equiv(a, a));
        _
    }
}
impl ExactEquiv for Rec {
    logic fn exact(a: Rec, b: Rec, h: @(a == b)) -> @(a === b) {
        rewrite (a == b) => unfold!(Self::equiv(a, b));   // h: a.key === b.key
        _                                                 // P0312: a.note is not compared
    }
}
```

`ExactEquiv`'s supertrait is `Equiv` (D1), so `==` and `===` coincide
both ways on an exact type: `exact` one way, `refl` and substitution the
other.

### How the proofs are written

Search does not see a closed `equiv` body, does not split an enum
variable into cases, and does not induct. So a law's body opens the
relation by a rewrite to its unfolding, `unfold!(Self::equiv(a, b))`
(the application `a == b` denotes; allowed in the relation's own module
under RFC 0063, one layer per RFC 0046), matches on the operands where
there are variants, so that `logic.match.refine` puts constructors in
place, and leaves the rest to holes. A relation through a helper fn
unfolds that too (`rewrite same_key(..) => unfold!(same_key(..))`).
For `Option`'s model:

```
impl<T: ?Discard + Eq> Equiv for ModelOf<Option<T>> {
    logic fn refl(a: Self) -> @(a == a) {
        rewrite (a == a) => unfold!(Self::equiv(a, a));
        match a {
            None => _,
            Some(x) => _,     // goal x == x at ModelOf<T>: rule R1, from x === x
        }
    }
}
impl<T: ?Discard + Eq> ExactEquiv for ModelOf<Option<T>> where ModelOf<T>: ExactEquiv {
    logic fn exact(a: Self, b: Self, h: @(a == b)) -> @(a === b) {
        rewrite (a == b) => unfold!(Self::equiv(a, b));   // h now reads as the match
        match a {
            None => match b { None => _, Some(_) => _ },  // second arm: h is False
            Some(x) => match b {
                None => _,                                // h is False
                Some(y) => _,  // h: x == y; rule X1 gives x === y; the fields' equation proves Some(x) === Some(y)
            },
        }
    }
}
```

Each match is `n` arms, one per variant, plus one catch-all, using the
rule of the next section: in the catch-all arm the facts and goal are
matches on a variable known to miss every variant listed, so they
reduce to their own catch-all (`false` for a derived relation). For an
enum of `n` variants `symm` and `exact` take `n` outer arms with `n`
inner matches of two arms each, and `trans` one more level in the
same-variant arms: `O(n)` arms in all. The same-variant arms are holes the payloads' laws close
(rules S, T, R1, X1). A tuple's proofs are one arm: a match on each
operand's tuple pattern, so that the goal compares constructor values.
`List<T>`'s proofs are a recursive lemma each (`#[decreases(a)]`).

**Recursive types.** Where a payload's type is the type itself, its
goal sits at the impl being checked, where the rules may not use that
impl (below). The derive then writes the structural recursive call
explicitly (`Self::symm(l1, l2, h)` on the smaller payloads, allowed by
`logic.fn.total`), as `List<T>`'s proofs do. Mutually recursive types
cannot be derived, since logic fns admit no mutual recursion; their
authors write the members. Each std proof is checked once, when std is checked at
toolchain build.

### Catch-all arms (`logic.match.rest`, decided 2026-12-19 03:29Z)

Today a catch-all arm learns nothing (`logic.match.refine` replaces the
variable only by a pattern), so a fact like
`match b { V1(y) => x == y, _ => false }` stays stuck under
`match b { V1(y) => .., _ => .. }`'s `_` arm. Two additions, general to
every logical `match`, not only to these proofs:

- In a `match v` on a logical variable that is not a proof, an arm
  after arms with patterns `p1 .. pk` is checked with the fact
  `!matches!(v, p1) && .. && !matches!(v, pk)` (each `pi` without its
  guard; an arm with a guard adds nothing). The fact can be named with
  RFC 0039's arm naming, so it is capturable like every other.
- Search reduces a `match v { q1 => e1, .., qm => em }` in a fact or
  goal to its first arm `qj => ej` when every earlier `qi` is excluded:
  a known fact `!matches!(v, p)` excludes `qi` when `p` is a variant
  pattern with only bindings and wildcards in its payload and `qi` has
  the same variant. The proof is a case split on `v`: each excluded
  variant contradicts its fact, and the others are the arm `qj`.

```
logic fn f(b: Option<Nat>, x: Nat, h: @(x === 0)) -> @(match b { Some(y) => y === y, _ => x === 0 }) {
    match b {
        Some(y) => _,      // y === y
        _ => _,            // accept: b is not Some(_), so the goal reduces to x === 0, which h proves
    }
}
```

Cost: one lookup of exclusion facts when search evaluates a `match` on
a variable, and a proof term linear in the variants.

### What search does with the laws (`logic.hole.laws`)

The standing rule is that knowledge the compiler can use goes into
search as built-in reading rules, not as lemmas search looks up (and
search never uses std lemmas, decided 2026-12-09). These rules apply a
type's own law members through its evidence; they are the trait's
contract, like the facts of a call's `gives`, not library lemmas.

The rules extend the first of `logic.hole`'s three steps, the known
fact. The fact rules (X1, X2, R2) apply to every *known* fact in the
sense of `logic.hole.fact` (a part of a `&&` fact, the conclusion of a
`==>` fact whose premise is known, a case of a split), in its
fact-closure step, again in each case of a split; each fires once per
source fact, and a fact already known is not added again. The goal
rules (R1, S, T) apply when the goal, or a goal `logic.hole.fact`
reduces it to (a side of `||`, a case), is an `==` at `T`: S and T look
only at known facts, and R1's subgoal `a === b` is searched by all
three steps (fact, `compute`, `linear`). Evidence for a trait at a type
`T` is an implementation the trait solver finds, or a bound in scope
(directly, through a supertrait, through `T: PartialEq` giving
`ModelOf<T>: PartialEquiv`, or through `T: Eq` giving
`ModelOf<T>: Equiv`). Elaboration runs after type checking, so
`T` is fully known when evidence is looked up; the lookup is cached per
type.

At a type `T` with `ExactEquiv` evidence:

- **X1.** A fact `a == b` is also the fact `a === b`, by `T::exact`.
  The new fact is read like any other, so an equation between
  constructor values gives its fields' equations and `linear` sees
  equal atoms.
- **X2.** A fact `!(a === b)` is also the fact `!(a == b)` (the
  contrapositive of `exact`).

At a type `T` with `Equiv` evidence (so also at every exact type):

- **R1.** A goal `a == b` also holds when the goal `a === b` does, by
  substituting along it in `T::refl(a)`.
- **R2.** A fact `!(a == b)` is also the fact `!(a === b)` (the
  contrapositive of `refl`).

At a type `T` with `PartialEquiv` evidence (so at every `Equiv` type):

- **S.** A goal `b == a` holds when the fact `a == b` is known, by
  `T::symm`.
- **T.** A goal `a == c` holds when facts relating `a` to some `b` and
  `b` to `c` are known, each in either direction (`a == b` or
  `b == a`, `b == c` or `c == b`), by `T::trans` and `T::symm`. One
  step: search does not chain.

Where `T`'s `==` already is kernel equality (`Nat`, `Int`, `bool`, the
bounded integers), X1 adds nothing and is skipped.

**Termination.** No rule produces a `==` fact. X1 produces `===`
facts, which no rule reads. X2 and R2 turn a negation into the other
negation, so at an exact type each can feed the other, but the result
is the fact it started from, which is not added again; each fires once
per source fact. R1, S and T are goal-directed and take one step. So the
rules end. Cost: one cached evidence query per `==` type, one fact per `==`
fact at an exact type (X1), and for each `==` goal at most three extra
alternatives (R1, S, and T's scan of the `==` facts at the same type).
Because S and T are goal-directed, the `==` facts are not doubled and
`linear`'s 32-fact cap is not pushed.

**No law proves itself.** Inside the members of an implementation `I`,
and in the bodies they open, the rules do not use evidence that
resolves to `I` itself. Otherwise `logic fn symm(..) { _ }` would close
by rule S as `Self::symm(a, b, h)`. Only `I` itself is excluded: the
impls of one type may use each other, so `exact` may use R1, S and T,
and `symm` may use R1 (the type's `Equiv` impl) and X1. A helper fn
that a member calls and that reaches `I` through evidence (`Lt::symm`
calling `back::<Lt>`, which uses rule S at `Lt`) is a cycle among logic
fns: the elaborator's check of logical cycles rejects it, and
`logic.fn.total` admits no mutual recursion.

```
logic fn back<T: Copy + PartialEquiv>(a: T, b: T, h: @(a == b)) -> @(b == a) { _ }    // accept (S)
logic fn step<T: Copy + PartialEquiv>(a: T, b: T, c: T,
    h: @(a == b), g: @(c == b)) -> @(a == c) { _ }                                     // accept (T)
logic fn two<T: Copy + PartialEquiv>(a: T, b: T, c: T, d: T,
    h: @(a == b), g: @(b == c), k: @(c == d)) -> @(a == d) { _ }                       // reject: two steps
logic fn gen<T: ExactEquiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }              // accept (X1)
logic fn weak<T: Equiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }                  // reject
logic fn pair(a: (Nat, Nat), b: (Nat, Nat), h: @(a == b)) -> @(a === b) { _ }           // accept (X1)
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
`logic.hole.laws` a rewrite along a known `a == b` at an exact type just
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
| bounded integers (`Nat32`, ..) | yes | their `==` is `===` (`logic.eq.equiv`); impls from their builtin declaration |
| `()`, tuples up to 12 | when every component does | componentwise; written by the existing tuple generator (`cargo xtask std`) |
| `List<T>` | when `T` does | `list_equiv` is elementwise; proved by a recursive lemma on the list |
| `ModelOf<Option<T>>`, `ModelOf<Result<T, E>>` | when the payloads' models do | variant and payload |
| `f32`, `f64` | no | today the float model is opaque (`gen.std`), so nothing could prove the law. Under RFC 0060 the model is the IEEE value and `==` is IEEE equality, which relates `0.0` and `-0.0` (different models) and is not reflexive at NaN, so it is not even `Equiv` |
| `Total<F>` (RFC 0060) | yes, once floats are built | its relation is totalOrder equality on the bits and its model is the bits. RFC 0060's impls for it gain `symm`, `trans` and `refl` like every other |

The headers state the model bounds the relations use:

```
impl<T: ?Discard + Eq> ExactEquiv for ModelOf<Option<T>> where ModelOf<T>: ExactEquiv { .. }
impl<T: ?Discard + Eq, E: ?Discard + Eq> ExactEquiv for ModelOf<Result<T, E>>
    where ModelOf<T>: ExactEquiv, ModelOf<E>: ExactEquiv { .. }
impl<T: ExactEquiv> ExactEquiv for List<T> { .. }
impl<A0: ?Discard + ExactEquiv, A1: ?Discard + ExactEquiv> ExactEquiv for (A0, A1) { .. }
```

Every std `PartialEquiv` and `Equiv` implementation also writes `symm`,
`trans` and `refl`: `Nat`, `Int`, `bool` and `()` by holes (their
relation is `===`), the tuples through the generator, `Option`/`Result`
models and `List<T>` as above. Builtin carriers with no source (`Seq`,
`Set`, the bounded integers) get theirs from their builtin
declaration, as checked terms like their `equiv`.

### Derive

`#[model(derive(PartialEquiv, Equiv, ExactEquiv))]` on a runtime type,
and the same names in the `derive` of a logical type, write each
implementation with all its members' proofs (`gen.derive.exact-equiv`,
extending `gen.derive.model.relations`). Derives go through macros
(decided 2026-12-10, D6), so the proofs are ordinary code in the type's
module, checked like written ones; the template is
`compiler/crates/resolve/src/comparison_derives/template.rs`. The
`ExactEquiv` derive requires `ExactEquiv` of every compared component's
type, and reports a missing one at the derive (P0225). For a struct:

```
impl ExactEquiv for P {
    logic fn exact(a: P, b: P, h: @(a == b)) -> @(a === b) {
        rewrite (a == b) => unfold!(Self::equiv(a, b));     // h: a.x == b.x && a.y == b.y
        match a { P { x: x1, y: y1 } => match b { P { x: x2, y: y2 } => _ } }
    }
}
```

`symm`, `trans` and `refl` take the forms above. A hand-written relation
gets no derive; its author writes the members.

### What is deleted

- In `compiler/crates/types/src/founded.rs`: `relation_shape`,
  `classify`, `classify_match`, `Law`, `Solver::comparison_law`, the
  P0225 errors "cannot establish symmetry and transitivity for this
  `PartialEquiv` implementation" and "cannot establish `Equiv`", and
  the skip of std (`!world.in_std(..)`).
- In `lean/Reference/Check.lean` (the Lean typer reference, on #270's
  line): `lawShape`, `relationShape`, `relationLaws` and the skip of
  std (`files[..].standard`), so the two typers keep agreeing.

### Migration

Every hand-written `PartialEquiv` or `Equiv` impl gains its members;
the verdicts of decided examples do not change except where listed.
The build PR carries these with the `expectation-change` label:

| Site | Change |
|---|---|
| `std/logical/mod.prvb`, `std/option/option.prvb`, `std/result/result.prvb`, `std/README.md` (lines 42, 58) | members written as above |
| `std/tuple/tuple.prvb` | generated by `compiler/xtask/src/stdgen.rs` with the members |
| builtins (`Seq`, `Set`, bounded integers) | members from the builtin declaration |
| `litmus/logic-hole/constructor-facts.accept.prvb`, `litmus/types-class/structural-written-eq.accept.prvb` | add members (or rely on the derive); verdicts unchanged |
| derived relations (e.g. `litmus/types-class/structural-enum.accept.prvb`) | the derive writes the members; verdicts unchanged |
| `compiler/crates/types/tests/type_decisions.rs`; types UI cases `relation-laws`, `operators`, `propositions`; `compiler/crates/driver/tests/build_commands.rs` (2 impls, 7 derives); `compiler/crates/elab/tests/logical.rs` (the selected-relation and structural-model tests); `compiler/crates/resolve/tests/resolve.rs`; `compiler/crates/syntax/tests/ui/attributes.prvb`; `compiler/xtask/src/parse_reference.rs` | add members. `relation-laws`'s form-check rejections become P0312 at a member, its "cannot establish `Equiv`" becomes "is missing `refl`" or P0312 at `refl` |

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
| `gen.std.logical.laws` | `litmus/gen-equiv-laws/members-written.accept.prvb`, `litmus/gen-equiv-laws/symm-missing.reject.prvb`, `litmus/gen-equiv-laws/order-not-symmetric.reject.prvb`, `litmus/gen-equiv-laws/self-proof.reject.prvb`, `litmus/gen-equiv-laws/helper-cycle.reject.prvb`, `litmus/gen-equiv-laws/helper-relation.accept.prvb`, `litmus/gen-equiv-laws/parenthesized-relation.accept.prvb` |
| `gen.std.logical.refl` | `litmus/gen-exact-equiv/refl-missing.reject.prvb`, `litmus/gen-exact-equiv/refl-written.accept.prvb`, `litmus/gen-exact-equiv/goal-equiv.accept.prvb` |
| `gen.std.exact-equiv` | `litmus/gen-exact-equiv/key-only.reject.prvb`, `litmus/gen-exact-equiv/float-not-exact.reject.prvb`, `litmus/gen-exact-equiv/option-model.accept.prvb`, `litmus/gen-exact-equiv/list.accept.prvb` |
| `gen.derive.exact-equiv` | `litmus/gen-equiv-laws/derive-writes-laws.accept.prvb`, `litmus/gen-exact-equiv/struct-derive.accept.prvb`, `litmus/gen-exact-equiv/derive-inexact-field.reject.prvb` |
| `logic.hole.laws` | `litmus/gen-exact-equiv/tuple-fact.accept.prvb`, `litmus/gen-exact-equiv/generic-bound.accept.prvb`, `litmus/gen-exact-equiv/generic-equiv-only.reject.prvb`, `litmus/gen-exact-equiv/goal-equiv.accept.prvb`, `litmus/gen-exact-equiv/runtime-branch.accept.prvb`, `litmus/gen-exact-equiv/rewrite-equiv.reject.prvb`, `litmus/gen-equiv-laws/generic-symm.accept.prvb`, `litmus/gen-equiv-laws/generic-trans.accept.prvb`, `litmus/gen-equiv-laws/two-steps.reject.prvb` |
| `logic.match.rest` | `litmus/gen-equiv-laws/catch-all.accept.prvb`, `litmus/gen-equiv-laws/catch-all-guard.reject.prvb` |
| `gen.std.exact-equiv.helper` | `litmus/gen-exact-equiv/rewrite-helper.accept.prvb`, `litmus/gen-exact-equiv/helper-needs-exact.reject.prvb` |

Changed legacy rules, revised in the acceptance PR: `gen.std.logical`
(the `PartialEquiv` row's laws become "`symm`, `trans`
(`gen.std.logical.laws`)", the `Equiv` row's "`refl`"), `logic.hole`
("exactly three things": the fact step now includes `logic.hole.laws`),
and `gen.derive.model.relations` (derives write the members).

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Three members on std traits, one new trait and lang item `logic.exact_equiv`. Every impl writes its members (Migration). `PartialEq`/`Eq` are unchanged and do not imply `ExactEquiv`. |
| Contracts, logic and proofs | Every law has a name (`T::symm(a, b, h)`), as the 2026-12-09 rule that every implicit fact be nameable asks. `==` still permits no substitution; `exact` and the helper convert explicitly, search by `logic.hole.laws`. |
| RFC 0063 sealing | The relation stays closed. Its laws are its public face: callers outside the module, and every generic caller, use the members without opening the body. Inside its module a body is opened only by a written unfolding (`logic.unfold.open`). |
| Floats (RFC 0060) | `f32`/`f64` cannot implement `ExactEquiv`; `Total<F>` can. RFC 0060's relation impls gain the members. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | Logical only; erased. Runtime `==` still calls `eq`, whose contract is unchanged. |
| Modules, compilation and caching | std: once at toolchain build. User code: up to four proofs per relation, `O(n)` arms for an enum of `n` variants, plus the search rules. To be measured against the 5% rule in the build. |
| C interoperability | None. |
| Diagnostics | Two P0225 messages of the form check go away. A false law is P0312 at its member; a missing member, or a missing impl a bound needs, is P0225. |
| Trust model and Lean model | Removes an unlisted assumption (the form check and the std skip). No axiom, no Core primitive. There is no Lean model of elaboration's search: the rules are not trusted, since the kernel checks every term they produce; they are tested by the litmus examples. The Lean typer reference loses its copy of the form check. TRUST.md gains a line that search applies law members and adds no trust. |

## Alternatives

- **Keep the form check, have it emit proofs.** Sound, but relations
  outside the forms stay rejected and the laws stay unnamed. (Owner
  chose members, 2026-12-19 02:07Z.)
- **A marker with a compiler-checked shape for exactness** (PR #253).
  A second syntactic checker; the fact has no name.
- **One `<==>` member on `ExactEquiv`**, `Equiv` without members.
  Leaves reflexivity unnamed. (D2: owner chose Lean's split.)
- **Supertrait `PartialEquiv` for `ExactEquiv`.** More general; no std
  type needs it and Lean has no such class. (D1: owner chose `Equiv`.)
- **Default bodies `{ _ }` in the traits.** Saves lines, but a default
  would rarely prove itself (closed relations need the unfolding), and
  impls restate full trait signatures (decided 2026-12-09). (E2.)
- **No search rules for `symm`/`trans`.** Users call them by hand, and
  derives write every proof as a term. (E3.)
- **Chained transitivity.** A closure over the `==` facts; costlier and
  needs a cap. Not proposed.
- **Let `rewrite` take `==` at exact types.** A second meaning for
  `rewrite`. (D4: owner chose the helper.)

## Prior art

Rust's `Eq` and `StructuralPartialEq` (the latter gates constant
patterns on derived structural equality) say nothing usable in proofs.
Charter and Fungible in std already state their laws as members that return proofs (`comm`, `assoc`, `unit`, `same`). Lean 4 core is the model followed here. Its `==` is `BEq`, a `Bool`
function. `ReflBEq` has the member `rfl : a == a`; `LawfulBEq extends
ReflBEq` adds `eq_of_beq : a == b → a = b`; `PartialEquivBEq` (`symm`,
`trans`) and `EquivBEq extends PartialEquivBEq, ReflBEq` sit beside them
(`src/Init/Core.lean`, `src/Init/Data/BEq.lean`). Lean's simplifier
uses `LawfulBEq` to turn `==` into `=`. This RFC is the same structure,
with the relation in `Prop`.

## Unresolved questions

Decisions in [the issue](../../issues/exact-equivalence.md): the owner
decided E0-E3, D1-D7 and the catch-all rule on 2026-12-19; the text follows each
decision. Acceptance of the RFC as a whole is
the owner's.

Implementation, after acceptance and after #270 lands: the members and
std proofs; deleting the form check in Rust and the Lean typer
reference; the search rules; the derive macros; migration of the listed
sites; a compile-time benchmark. Two threads share it: the
equivalence-laws thread builds `symm`/`trans`, the form-check deletion
and their std proofs and derive; this thread builds `refl`, `exact`
and the search rules.
