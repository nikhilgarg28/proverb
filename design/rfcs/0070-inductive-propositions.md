# RFC 0070: Declared propositions in the core

- **Status:** draft
- **Issue:** issues/inductive-propositions.md
- **Supersedes:** none
- **Depends on:** RFC 0031 (recursive logical types, accepted: `core.decl.inductive`),
  RFC 0063 (opaque propositions, accepted: `logic.prop.opaque`)

## Summary

Chapter 5 already says what a declared proposition means in source
(`logic.prop.decl`, `logic.prop.build`, `logic.prop.match`,
`logic.prop.match.proof`): a `prop` defines a proposition by the ways it
can be proved, it may be recursive, and a match on its proof produces only
proofs. Neither kernel can represent one. The Rust kernel admits inductive
types in `Type` without indices (`proof_kernel/inductive.rs`), the Lean
adapter's request format has the same limit, and the typed tree stops at
"a proposition with its ways to prove it" (`typed_out.rs`).

This RFC proposes:

1. **The core rule** (`core.decl.prop`): a declared proposition with arms
   is an inductive family in `Prop`. Value parameters that a self-reference
   changes (`Reachable`'s `from`) become indices. One constructor per arm,
   with one argument per witness and one per *part* of the condition. Its
   recursor eliminates only into `Prop` (decision D2).
2. **Parts** (`logic.prop.decl.parts`, `logic.prop.build.parts`,
   `logic.prop.match.parts`): the top-level `&&` operands of an arm's
   condition. The build form already takes `@ (step, rest)`; the proof
   pattern gains the same form, so each part of a matched proof can be
   named (decision D4).
3. **Where a proposition may refer to itself** (`logic.prop.decl.recursive`,
   `.uniform`, `.mutual`): only as a whole part, possibly under `forall`
   and the right side of `==>`; type parameters unchanged; no cycles
   through other declarations (decisions D3, D5).
4. **Induction** (`logic.fn.total.prop`): a recursive lemma is structural
   when it recurses on a part that is a self-reference. It compiles to the
   recursor.

Accepting this RFC authorizes the rules of
[chapter 70](../../spec/70-proposed-inductive-propositions.md). It changes no
accepted rule's text and no decided example's outcome. The two decided
examples that need it, `litmus/logic-prop/witness-used-in-proof.accept.prvb`
and `litmus/logic-prop/witness-leaves-proof.reject.prvb`, go on the pending
ledger until the build lands.

Nothing in this RFC has run. Its examples are paper examples. The only
executed evidence is from an earlier implementation: a native Lean fixture
(`lean/PropCasesTests.lean`) admits `Reachable` with its conjunction split
into constructor arguments, and rejects the same declaration with the
self-reference moved into an implication's hypothesis.

## Motivation

The chapter 5 example is a reachability relation:

```
prop Reachable(from: State, to: State) {
    Same => { from === to }
    Via(middle: State) => { transition(from, middle) && Reachable(middle, to) }
}
```

Specifications need such relations: reachability, typing derivations,
"sorted", "is a permutation of", evaluation relations. Each is a least
fixed point, which a logic fn cannot state (a recursive logic fn returning
`Prop` must terminate on its arguments; `Reachable(a, b)` has no argument
that decreases). `exists |x: T| P` is itself the library proposition
`Exists` (`logic.prop.exists`), so `exists` waits on this RFC too.

Today `proverb check` on `litmus/logic-prop/witness-used-in-proof.accept.prvb`
reports P0900 "a proposition with its ways to prove it". The old path
compiled non-recursive declarations to an opaque bundle of checked terms;
that path is being deleted, and it never admitted a recursive one.

Three facts shape the design:

- **Indices are unavoidable.** `Reachable(middle, to)` passes `middle` for
  `from`. Lean's kernel, which both kernels follow, needs parameters to be
  unchanged in every self-reference; a changing one is an index. The spec
  already keeps every arm's conclusion at the declared parameters
  (`logic.prop.decl`: "Every parameter is shared by all arms"), so the
  families needed are the simple kind whose constructors end at their own
  variables.
- **The conjunction must be split.** Lean rejects `Reachable` with the
  condition as one `And (transition ..) (Reachable middle to)` argument: it
  is a nested occurrence whose argument mentions a constructor's local
  variable. With the two conjuncts as two constructor arguments it is a
  plain, strictly positive family (checked in the 12-04 fixture).
- **Induction needs a name for the smaller proof.** A lemma about every
  reachable pair recurses on the `Reachable(middle, to)` inside a `Via`
  proof. Today a proof pattern binds only the whole condition (`@ h`),
  and nothing names one conjunct of a proof. A part found by proof search
  is not something a termination rule can point at.

## Design

### Parts

The *parts* of a condition are the operands of its top-level `&&`, left to
right; parentheses group. `@ (p1, .., pn)` already builds an arm from one
proof per part (`logic.prop.build`); this RFC states that and gives the
proof pattern the same form:

```
match r {
    Reachable::Same @ eq => ..,                // eq: @(from === to)
    Reachable::Via(m) @ (step, rest) => ..,    // step: @transition(from, m)
                                               // rest: @Reachable(m, to)
}
```

`@ h` keeps binding the whole condition. A wrong number of proofs or
names is P0264 (new code; number to be confirmed by the coordinator).
Parts are what the core's constructor takes, so build and match are the
constructor and its arguments with nothing in between. A later part may
use earlier parts' facts, as the right side of `&&` may use its left
(Dafny-style, `logic.prove`): the constructor's arguments form a telescope,
so this costs nothing.

### Where a self-reference may stand

Only as a whole part, or a whole part under `forall` binders and right
sides of `==>` (strictly positive positions):

```
prop Acc(x: Nat) {
    Intro => { forall |y: Nat| y < x ==> Acc(y) }        // allowed
}
prop Bad(n: Nat) { Flip => { Bad(n) ==> n === 0 } }     // P0239: negative
prop Either(n: Nat) { E => { Either(n + 1) || n === 0 } } // P0239: under ||
```

`||`, `exists` and other propositions would be nested occurrences. Lean
admits nested occurrences only when their arguments do not mention
constructor variables, which a recursive relation's always do, and each
has a direct spelling: two arms in place of `||`, a witness in place of
`exists`. A self-reference never appears in a witness's type or its own
arguments. Type parameters pass unchanged (`.uniform`), as for logical
types. P0239, today "a logical type that refers to itself where it
cannot", covers propositions too; its page gains the cases.

**No mutual propositions** (`.mutual`, decision D5). `Even`/`Odd` written in
terms of each other is P0239, as a cycle of logical types is under RFC
0031. One family with a `Bool` index says the same thing. Mutual blocks can
come later for both types and propositions together.

### The core

```
inductive Reachable : State -> State -> Prop
  | Same : (from to : State) -> from = to -> Reachable from to
  | Via  : (from to : State) -> (middle : State) ->
           transition from middle -> Reachable middle to -> Reachable from to
```

- **Parameters and indices.** Type parameters (with the interfaces of
  their bounds, as a generic logic fn takes them) and the longest prefix of
  value parameters that every self-reference passes unchanged are
  parameters; the rest are indices. `Reachable` has none of the first kind,
  since `from` comes first and changes.
- **Constructors.** One per arm: parameters, the indices as the
  constructor's own variables, the witnesses, one proof per part. The
  conclusion is always the family at those variables; the source has no
  way to write a specialized conclusion, an arm says it with an equality.
- **Admission.** Lean 4's rules for an inductive family in `Prop`, with no
  nested or mutual occurrences: uniform parameters, strict positivity, and
  index arguments of self-references that do not mention the family. The
  Lean adapter hands the declaration to Lean's kernel; the Rust kernel
  grows indices, `Prop` targets and the positivity check with indices.
- **Elimination only into `Prop`** (decision D2). `R.rec`'s motive is
  `(indices) -> R params indices -> Prop`. Lean would let a few
  propositions eliminate into `Type` (syntactic subsingletons such as a
  one-arm proposition whose parts are all proofs); Proverb never uses that,
  because `logic.prop.match.proof` already says a match on a proof yields a
  proof. Where Lean's recursor has a universe parameter the adapter fixes
  it at 0, so the two kernels agree on one recursor type. The empty match
  on a proof of a proposition with no arms is a `Prop`-motive elimination
  into `False`, then `False.elim` (`logic.unreachable`).
- **Opaque propositions** (`prop Dead(k: Lifetime);`) are unchanged: the
  sealed definition of RFC 0063. `prop P {}` is a family with no
  constructors, which proves `False` by elimination.

### Elaboration

- **Build.** `R::Arm(w..) @ (p1, .., pn)` is the constructor applied to the
  parameters and indices of the expected proposition, the witnesses and the
  parts. `@ h` with a whole condition of several parts is taken apart by
  the conjunction's projections.
- **Match.** A match on `h: @R(a1, .., ak)` is `R.rec` with the motive
  `fun i.. _ => i1 === a1 ==> .. ==> Goal`, applied to `h` and `rfl`s. Each
  minor premise receives the constructor's variables, witnesses, parts and
  index equalities, and rewrites the parts with the equalities so that the
  arm's names are at the matched arguments, as the source says. One rule
  for every match, with no special case for variable arguments.
- **Induction.** A structural recursive call (`logic.fn.total.prop`) is the
  induction hypothesis for that part. The lemma compiles to one `R.rec`
  whose motive is its result proposition, abstracted over the indices;
  every other proof parameter that mentions the indices is generalized into
  the motive. A call on a name bound by `@ h`, or on a proof derived from
  a part, is not structural: the termination rule reads names, never
  proofs.
- **Exists.** `exists |x: T| P` is `Exists<T>(|x: T| P)` with arm
  `Witness(x: T) => { p(x) }`, built and matched by these rules.

### Proof search

Unchanged. Search treats `R(args)` as an atom: a proof of it in scope is a
fact it can pass, and it never builds a declared proposition, opens one, or
tries its arms. The `@` part of a build is always written
(`logic.prop.build`); a hole inside one part is filled as any hole is.
Automatic arm unfolding stays the open question of
`issues/proposition-arm-unfolding.md`.

## Rules

| Rule | Examples |
|---|---|
| `logic.prop.decl.parts` | `litmus-packages/inductive-propositions/parts-dependent.accept.json`, `litmus-packages/inductive-propositions/parts-grouped.reject.json` |
| `logic.prop.build.parts` | `litmus-packages/inductive-propositions/reachable-build.accept.json`, `litmus-packages/inductive-propositions/build-parts-count.reject.json` |
| `logic.prop.match.parts` | `litmus-packages/inductive-propositions/reachable-trans.accept.json`, `litmus-packages/inductive-propositions/match-parts-count.reject.json` |
| `logic.prop.decl.recursive` | `litmus-packages/inductive-propositions/reachable-build.accept.json`, `litmus-packages/inductive-propositions/forall-part.accept.json`, `litmus-packages/inductive-propositions/self-reference-negative.reject.json`, `litmus-packages/inductive-propositions/self-reference-under-or.reject.json`, `litmus-packages/inductive-propositions/self-reference-in-witness.reject.json` |
| `logic.prop.decl.uniform` | `litmus-packages/inductive-propositions/generic-uniform.accept.json`, `litmus-packages/inductive-propositions/generic-varies.reject.json` |
| `logic.prop.decl.mutual` | `litmus-packages/inductive-propositions/single-family-parity.accept.json`, `litmus-packages/inductive-propositions/mutual-even-odd.reject.json` |
| `logic.fn.total.prop` | `litmus-packages/inductive-propositions/reachable-trans.accept.json`, `litmus-packages/inductive-propositions/induction-on-whole.reject.json`, `litmus-packages/inductive-propositions/induction-into-value.reject.json` |
| `core.decl.prop` | `litmus-packages/inductive-propositions/reachable-build.accept.json`, `litmus-packages/inductive-propositions/no-arms-absurd.accept.json`, `litmus-packages/inductive-propositions/induction-into-value.reject.json` |

`induction-into-value` is rejected by `logic.prop.match.proof` (P0232),
which `core.decl.prop`'s `Prop`-only recursor carries into the core.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None for types. A proposition's type parameters follow `types.logical.recursive.uniform`'s shape. |
| Contracts, logic and proofs | Declared propositions, recursive ones included, become checkable; `exists` gets its representation; recursive lemmas over proofs. Proof patterns gain `@ (h1, .., hn)`. |
| Ownership and permissions | None. Proofs carry no permission. |
| Erasure and runtime behavior | None: proofs and propositions erase. |
| Modules, compilation and caching | A proposition is admitted once per declaration, before definitions, like a logical type. Std's are admitted when std is checked at compiler build. |
| C interoperability | None. |
| Diagnostics | P0239 extended to propositions (its page gains the cases). New P0264: wrong number of parts. P0312 for a non-structural recursive call on a proof, as for logical types. P0232 unchanged. |
| Trust model and Lean model | No new trust: admission and recursors are kernel-checked; Lean's kernel is the reference. The Rust kernel gains inductive families with indices and `Prop` targets. Lean first: request format, adapter, comparison tests, then Rust. |

## Alternatives

- **Encode each proposition with no kernel change** (decision D1, option
  B). `Reachable(a, b) := forall (P: State -> State -> Prop),
  (forall x y, x === y ==> P(x, y)) ==> (forall x y m, transition(x, m) &&
  P(m, y) ==> P(x, y)) ==> P(a, b)`, built and matched by generated terms.
  It adds no kernel form, but every proposition carries generated
  machinery in elab, case analysis needs the pairing trick, terms grow with
  the number of arms, and neither kernel checks positivity: a wrong
  generator would silently produce a weaker proposition rather than a
  rejection.
- **Large elimination where Lean allows it** (D2, option B). Matches Lean
  exactly, but contradicts `logic.prop.match.proof` and gives the Rust
  kernel Lean's subsingleton test to reproduce for no program anyone writes.
- **Nested self-references** (D3, option B): under `||`, `exists` or another
  proposition. Lean rejects nearly every useful case (local variables in
  the nested arguments), and each has a direct spelling.
- **A generated induction principle** (D4, option B): `Reachable::induct`
  with an explicit motive, in place of structural recursion. Nameable, but
  a second way to do what recursion on a part already does, and it exposes
  motive syntax the language does not have.
- **Mutual propositions now** (D5, option B): the kernels need mutual
  blocks, which RFC 0031 also deferred. Better added for types and
  propositions together.

## Prior art

Lean 4 inductive families in `Prop` and their recursors, including the
"structure eta" and subsingleton elimination rules not adopted here. Coq's
`Inductive ... : Prop` with its sort-elimination restriction (the same
`Prop`-only default with the singleton exception). Dafny's `least
predicate`, which gives least fixed points with induction by recursion on
the predicate's derivation. F*'s inductive propositions in `prop`/`Type0`.

## Unresolved questions

Decisions D1 to D5 are in
[inductive-propositions](../../issues/inductive-propositions.md), each with
a recommendation; the rules here assume the recommendations.

Implementation sequence after acceptance and the merge: (1) Lean request
format with indices and `Prop` targets, adapter fixing the universe at 0,
litmus-core cases; (2) Rust kernel families with indices, `Prop`-only
recursor, differential tests against Lean; (3) typed tree for `prop` with
arms and the `@ (..)` pattern; (4) elaboration of build, match and
structural induction; (5) `Exists`. Verification: the chapter 70 litmus
programs, the two pending chapter 5 programs, and kernel comparison on
random families.
