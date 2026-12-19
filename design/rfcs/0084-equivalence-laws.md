# RFC 0084: The laws of `PartialEquiv` as checked members

- **Status:** draft
- **Issue:** issues/equivalence-laws.md
- **Supersedes:** none

## Summary

`PartialEquiv` gains two logic members, `symm` and `trans`. They are its
laws, stated as proofs the kernel checks:

```
#[attr(Lang { item: "logic.partial_equiv" })]
pub trait PartialEquiv: Logical {
    logic fn equiv(a: Self, b: Self) -> Prop;
    logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a);
    logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c);
}
```

`Equiv`'s reflexivity becomes the member `refl` of RFC 0083
(`gen.std.logical.refl`), which this RFC uses unchanged. With the three
members, every law of `gen.std.logical` is proved where it is
implemented, and has a name a user can write.

Accepting this RFC authorizes:

- the two members and their std proofs, including the std impls that are
  exempt from any law check today;
- deleting what is left of the check of a relation's laws by its form.
  RFC 0083 retires its reflexivity half (`Law::Reflexive`,
  `Solver::comparison_law`), since `refl` proves it. This RFC retires the
  rest: the symmetry and transitivity check in
  `compiler/crates/types/src/founded.rs` (`relation_shape`, `classify`,
  `classify_match` and the P0225 law error), its mirror in
  `lean/Reference/Check.lean` (`lawShape`, `relationShape`,
  `relationLaws`), and the exemption of std;
- derives that write the laws' proofs;
- two search rules, `logic.hole.equiv-laws`, that read `==` facts through
  `symm` and `trans` (decision E3).

It changes one decision in effect, not in words: M1-404's "one check of
the laws by form for every relation" (issues/chapter13-migration-expectations.md),
which no RFC decided, is replaced by proofs. Owner decision 8 (explicit
model relation, "checked normally") is what this RFC carries out.

The owner chose this fix on 2026-12-19 02:07Z
([record](../decisions/equivalence-laws-as-members.md)). Nothing here has
been run except the probes in Motivation; the examples are paper examples
with the outcomes this RFC proposes.

## Motivation

`gen.std.logical` says `PartialEquiv` is symmetric and transitive and
`Equiv` is reflexive. Nothing proves it. Since PR #254 (12-14), a written
relation is accepted only if its body is one expression of a fixed form:
`true`, `false`, `a === b`, `a.f == b.f`, `&&`, or a `match` on both
operands. std is skipped. Nothing reads the laws either, so they are
promises that no one can use:

```
// rejected today: P0312, no fact proves it (probed on #270's compiler)
logic fn refl<T: Copy + Equiv>(x: T) -> @(x == x) { _ }
logic fn sym<T: Copy + PartialEquiv>(x: T, y: T, h: @(x == y)) -> @(y == x) { _ }
logic fn refl_pair(x: (Nat, Nat)) -> @(x == x) { _ }
```

The form check also rejects relations whose laws hold:

```
#[derive(Logical, Copy)]
struct K { key: Nat, note: Nat }
impl PartialEquiv for K {
    // rejected today: P0225 "cannot establish symmetry and transitivity"
    logic fn equiv(a: Self, b: Self) -> Prop { (a.key == b.key) }
}

logic fn same_key(a: Nat, b: Nat) -> Prop { a === b }
#[derive(Logical, Copy)]
struct J { key: Nat }
impl PartialEquiv for J {
    // rejected today, the same way
    logic fn equiv(a: Self, b: Self) -> Prop { same_key(a.key, b.key) }
}
```

and it cannot express the relation `logic.eq.equiv` uses as its own
example, a set kept as a sorted list, whose laws need induction.

No unsound program was found. The form check accepts only relations
whose laws hold, and no rule consumes a law. But that is soundness by a
second, syntactic checker beside the kernel, which TRUST.md does not
list; and RFC 0083 is about to make search read `==` through laws.

## Design

### The members

`symm` and `trans` are ordinary logic members with no default. An
implementation defines them. Search does not see a closed `equiv` body,
does not split an enum into cases and does not induct, so a body opens
the relation by a rewrite to its unfolding (allowed in the relation's
own module, RFC 0063), matches on the operands where there are variants,
and leaves the rest to a hole. This is the form RFC 0083 uses for
`refl` and `exact` ("How the proofs are written"):

```
#[derive(Logical, Copy)]
struct Rec { key: Nat, note: Nat }
impl PartialEquiv for Rec {
    logic fn equiv(a: Rec, b: Rec) -> Prop { a.key === b.key }
    logic fn symm(a: Rec, b: Rec, h: @(a == b)) -> @(b == a) {
        rewrite (a == b) => unfold!(a == b);   // h: a.key === b.key
        rewrite (b == a) => unfold!(b == a);   // goal: b.key === a.key
        _
    }
    logic fn trans(a: Rec, b: Rec, c: Rec, h1: @(a == b), h2: @(b == c)) -> @(a == c) {
        rewrite (a == b) => unfold!(a == b);
        rewrite (b == c) => unfold!(b == c);
        rewrite (a == c) => unfold!(a == c);
        _
    }
}
impl Equiv for Rec { logic fn refl(a: Rec) -> @(a == a) { .. } }   // RFC 0083
```

For an enum the body matches both operands (all three for `trans`)
variant by variant, as RFC 0083's `Option` proofs do; the arms whose
variants differ have `False` among their facts, and the same-variant
arms are holes that the payloads' laws close (`logic.hole.equiv-laws`).

A member that is missing is P0225, as for any trait member. A body that
does not prove its law is P0312 at the member:

```
impl PartialEquiv for Bad {
    logic fn equiv(a: Bad, b: Bad) -> Prop { a.n < b.n }
    logic fn symm(a: Bad, b: Bad, h: @(a == b)) -> @(b == a) { _ }   // P0312
    ..
}
```

Any relation can be written now, as long as its author can prove its
laws: through a helper fn (one more unfolding), in parentheses, by
induction with a recursive lemma, or by calling a component's member.

### What search does with them (`logic.hole.equiv-laws`, decision E3)

Two rules join the fact reading of `logic.hole.fact`, in the form of
RFC 0083's `logic.hole.exact`. Let `T` have `PartialEquiv` evidence at
the hole: an implementation the trait solver finds, or a bound in scope.

1. A fact `a == b` at `T` is also the fact `b == a`, by `T::symm`.
2. A goal `a == c` at `T` holds when facts `a == b` and `b == c` at `T`
   are known for some `b`, by `T::trans`. One step: the two facts must
   already be known (after rule 1); search does not chain.

A fact so produced is not read by these rules again, so neither rule
loops. Rule 1 at most doubles the `==` facts; rule 2 is a lookup per
`==` goal over the `==` facts at the same type.

```
logic fn back<T: Copy + PartialEquiv>(a: T, b: T, h: @(a == b)) -> @(b == a) { _ }   // accept
logic fn step<T: Copy + PartialEquiv>(a: T, b: T, c: T, h: @(a == b), g: @(c == b)) -> @(a == c) { _ }   // accept
logic fn two<T: Copy + PartialEquiv>(a: T, b: T, c: T, d: T,
    h: @(a == b), g: @(b == c), k: @(c == d)) -> @(a == d) { _ }   // reject: P0312, two steps
```

With these rules, once a field-wise relation is unfolded, the hole
finds each component's law: in `Spot`'s `symm`, the fact
`a.row == b.row && a.col == b.col` is split into its conjuncts, and rule 1
reads each the other way round at the component's type, which is the
goal's conjuncts. In `trans`, rule 2 closes each component's goal from
the two facts at that component.

### Derive

`#[model(derive(PartialEquiv))]`, and `PartialEquiv` in the `derive` of a
logical type, write `symm` and `trans` beside `equiv`, as
`derive(Equiv)` writes RFC 0083's `refl`. Derives go through macros
(decided 2026-12-10), so the proofs are ordinary code and are checked
like written ones. The macro writes them in the form above: the rewrite
to the unfolding, a match on the operands for an enum, holes in the arms.
A component without `PartialEquiv` is the existing P0225 at the derive.

### std

Every std implementation proves its laws, and the std exemption goes:

| Type | Laws |
|---|---|
| `Nat`, `Int`, `bool`, `()` | `equiv` is `===`: holes |
| tuples of 1 to 12 | a rewrite to the unfolding and a match on the operands, written by the generator in `compiler/xtask/src/stdgen.rs` |
| `ModelOf<Option<T>>`, `ModelOf<Result<T, E>>` | the unfolding and a match on the operands |
| `List<T>` | a recursive lemma each (`#[decreases(a)]`), when it implements `PartialEquiv` |
| builtin carriers with no source (`Seq`, `Set`, the bounded integers) | their builtin declaration supplies `symm` and `trans` as checked terms, as RFC 0083 does for `refl` |

std is checked once, when the toolchain is built (`proverb std build`),
so the proofs cost a user's build nothing.

### What is deleted

- The rest of the form check, after RFC 0083 removes its reflexivity
  half: the classifier and the P0225 error "cannot establish symmetry and
  transitivity for this `PartialEquiv` implementation". A law that fails
  is P0312 at its member; a missing member or a component without the
  trait is the existing P0225.
- The same in the Lean typer reference, so the two typers keep agreeing.
- The skip of std.

## Rules

| Rule | Examples |
|---|---|
| `gen.std.logical.laws` | `litmus/gen-equiv-laws/members-written.accept.prvb`, `litmus/gen-equiv-laws/symm-missing.reject.prvb`, `litmus/gen-equiv-laws/order-not-symmetric.reject.prvb`, `litmus/gen-equiv-laws/helper-relation.accept.prvb`, `litmus/gen-equiv-laws/parenthesized-relation.accept.prvb`, `litmus/gen-equiv-laws/derive-writes-laws.accept.prvb` |
| `logic.hole.equiv-laws` | `litmus/gen-equiv-laws/generic-symm.accept.prvb`, `litmus/gen-equiv-laws/generic-trans.accept.prvb`, `litmus/gen-equiv-laws/two-steps.reject.prvb` |

On acceptance `gen.std.logical`'s table changes too: the `PartialEquiv`
row's laws become "`symm`, `trans` (`gen.std.logical.laws`)" and the
`Equiv` row's becomes "`refl` (`gen.std.logical.refl`, RFC 0083)". That
edit is made in the acceptance PR, with the chapter 84 rules moved into
chapters 5 and 7.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Two members on a std trait. Every `PartialEquiv` impl gains them: std's (rewritten here) and the hand-written ones in litmus and UI tests (listed under Migration). |
| Contracts, logic and proofs | The laws become nameable (`T::symm(a, b, h)`), as the 2026-12-09 rule that every implicit fact be nameable asks. `==` still permits no substitution. |
| RFC 0083 | Uses its `refl` unchanged, and its proof form. 0083 retires the reflexivity half of the form check; this RFC the rest. Its examples that implement `PartialEquiv` gain `symm`/`trans` (migration). Its four rules and these two apply side by side; none reads another's output. |
| RFC 0063 sealing | A closed relation's laws are the public face of its body, as `exact` is. Outside its module, generic and concrete callers use the members; inside, the hole may open the body. |
| Search | Two rules (E3). No chaining. Cost: a solver query per `==` type at a hole, cached, and a scan of the `==` facts for each `==` goal. |
| Derives | Each derived relation adds two small checked proofs. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | Logical only; erased. `PartialEq::eq`'s contract is unchanged. |
| Modules, compilation and caching | std: once at toolchain build. User code: two proofs per relation, plus the search rules. To be measured against the 5% rule in the build. |
| C interoperability | None. |
| Diagnostics | Two P0225 messages go away. A false law reads as P0312 at the member, naming the law in its note. |
| Trust model and Lean model | Removes an unlisted assumption (the form check and the std skip). No axiom, no Core primitive. The search rules go into the Lean search model first. |

### Migration

Hand-written `PartialEquiv` impls gain the two members with hole bodies;
their verdicts do not change. On #270's line: `litmus/logic-eq/equivalence-selected-relation.accept.prvb`,
`litmus/logic-eq/equivalence-selected-relation-variant-2.reject.prvb`
and the PartialEquiv impls in the types UI cases `relation-laws`,
`operators` and `propositions`, and `type_decisions.rs`. The
`relation-laws` case's two form-check rejections become P0312 at a
member. RFC 0083's examples gain the members when both are accepted.
The build PR carries these with the `expectation-change` label.

## Alternatives

- **Keep the form check, have it emit proofs.** Sound, but relations
  outside the forms stay rejected and the laws stay unnamed.
- **Keep today's design.** Nothing unsound is reachable now, but RFC
  0083's search rules would rest on an unproved law, and generic code
  stays unable to use any law.
- **Default bodies `{ _ }` in the trait.** Saves two lines per impl, but
  RFC 0083's `refl` has no default, and impls restate full trait
  signatures (decided 2026-12-09).
- **No search rules (E3).** Users call `T::symm` and `T::trans` by hand,
  and derives write every proof as a term. Simpler search; more written
  proof.
- **Chained transitivity.** A closure over the `==` facts; costlier and
  unbounded without a cap. Not proposed.

## Prior art

Lean 4 core: `PartialEquivBEq` has `symm : a == b → b == a` and
`trans : a == b → b == c → a == c`; `EquivBEq extends PartialEquivBEq,
ReflBEq` (`src/Init/Data/BEq.lean`). This RFC follows it with the
relation in `Prop`. Charter and Fungible in Proverb's std already state
their laws as members that return proofs (`comm`, `assoc`, `unit`,
`same`).

## Unresolved questions

Decisions E1-E3 in [the issue](../../issues/equivalence-laws.md); the
text follows each recommendation. Implementation, after acceptance and
after #270 lands: the trait members and std proofs; the search rules in
the Lean search model with differential tests, then in the compiler;
deleting the form check in Rust and Lean; the derive macros; migration
of the listed examples; a compile-time benchmark.
