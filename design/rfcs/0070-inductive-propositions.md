# RFC 0070: Declared propositions in the core

- **Status:** accepted
- **Issue:** issues/inductive-propositions.md
- **Supersedes:** none
- **Depends on:** RFC 0031 (recursive logical types, accepted: `core.decl.inductive`, P0239, P0312),
  RFC 0042 (operand facts, accepted: `logic.facts.flow`), RFC 0065 (logical twins, accepted:
  `core.check.bound`). It mentions the opaque propositions of RFC 0063 (PR #191, open) and does not need them.

## Summary

Chapter 5 already says what a declared proposition means in source
(`logic.prop.decl`, `logic.prop.build`, `logic.prop.match`,
`logic.prop.match.proof`): a `prop` defines a proposition by the ways it
can be proved, it may be recursive, and a match on its proof produces only
proofs. The compiler does not support one yet: a `prop` with arms is P0300,
and neither kernel can represent it. This RFC proposes:

1. **`p || q` is a declared proposition** (`logic.prop.or`): `Or`, with arms
   `Left` and `Right`, as `exists` is `Exists` with the arm `Witness`. So a
   proof of `p || q` is split by an ordinary `match`:

   ```
   match h {
       Or::Left @ a => ..,     // a: @p
       Or::Right @ b => ..,    // b: @q
   }
   ```

2. **Parts** (`logic.prop.decl.parts`, `logic.prop.build.parts`,
   `logic.prop.match.parts`): the operands of the `&&` chain of an arm's
   condition. The build form gains a stated meaning for `@ (step, rest)`,
   and the proof pattern gains the same form, so each part of a matched
   proof can be named (D4).
3. **Where a proposition may refer to itself** (`logic.prop.decl.recursive`,
   `.uniform`, `.mutual`): only as a whole part, possibly under `forall`
   and the right side of `==>` (D3); type parameters unchanged; no cycles
   through other declarations (D5).
4. **Induction** (`logic.fn.total.prop`): a recursive lemma is structural
   when it recurses on a named part that is a self-reference.
5. **The core rule** (`core.decl.prop`, D1 and D2): a declared proposition
   with arms is an inductive family in `Prop`, used only to prove other
   propositions.

The owner decided D1 to D5 on 2026-12-13 and the arms of `Or` on
2026-12-23. Accepting this RFC authorizes the rules of
[chapter 70](../../spec/70-proposed-inductive-propositions.md), the
revisions to existing rules that chapter lists, and the changes to decided
examples in [Changes to decided examples](#changes-to-decided-examples).

Nothing in this RFC has run. Its examples are paper package cases; those
that use the proposed `@ (h1, .., hn)` proof pattern are marked `unparsed`.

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
fixed point, which a logic fn cannot state: a recursive logic fn returning
`Prop` must terminate on its arguments, and `Reachable(a, b)` has no
argument that decreases. `exists |x: T| P` is itself the library
proposition `Exists` (`logic.prop.exists`), so `exists` waits on this RFC
too.

Plain lemmas need them as well. A hole splits a `||` fact in few cases, and
RFC 0104 (being drafted) narrows it to the case where the other side is
impossible, so that checking stays fast. The programmer then writes the
split, and today there is no way to write it:

```
logic fn either(p: Prop, q: Prop, r: Prop,
                h: @(p || q), hp: @(p ==> r), hq: @(q ==> r)) -> @r {
    match h {
        Or::Left @ a => hp(a),
        Or::Right @ b => hq(b),
    }
}
```

Three facts shape the design:

- **Indices are unavoidable.** `Reachable(middle, to)` passes `middle` for
  `from`. The kernels need a *parameter* to be unchanged in every
  self-reference; one that changes is an *index*. The spec
  already keeps every arm's conclusion at the declared parameters
  (`logic.prop.decl`: "Every parameter is shared by all arms"), so the
  families needed are the simple kind whose constructors end at their own
  variables.
- **The conjunction must be split.** The kernels reject `Reachable` when
  `Via` holds one proof of `transition(from, middle) && Reachable(middle, to)`:
  the self-reference is then nested inside `&&` with an argument, `middle`,
  that only the arm knows. With the two conjuncts as two arguments it is a
  plain family (checked in the 12-04 fixture).
- **Induction needs a name for the smaller proof.** A lemma about every
  reachable pair recurses on the `Reachable(middle, to)` inside a `Via`
  proof. Today a proof pattern binds only the whole condition (`@ h`),
  and nothing names one conjunct of a proof. A part found by proof search
  is not something a termination rule can point at.

## Design

### `p || q` is `Or`

```
// std::logical
pub prop Or(p: Prop, q: Prop) {
    Left => { p }
    Right => { q }
}

pub prop Exists<T: Logical>(p: T -> Prop) {
    Witness(x: T) => { p(x) }
}
```

Where `||` makes a proposition, `p || q` *is* `Or(p, q)`: one proposition with
two spellings, so a proof of either is a proof of the other. A `bool`
operand `b` stands for `b === true`, as everywhere in a proposition. A `||`
between two `bool`s whose value is used as a `bool` stays the operation on
`bool`. `Or` and `Exists` join the standard names usable without an import
(`mod.prelude`), since the operators that produce them need none.

- **Build.** `Or::Left @ h` proves `p || q` from a proof of `p`, and
  `Or::Right @ h` from a proof of `q`.
- **Match.** Both arms are required. The match proves its goal in each arm,
  and like every match on a proof it cannot return a value.
- **The right side knows the left failed.** `i >= n || v[i] === 0` is well
  formed because `v[i]` may use `i < n` (`logic.facts.flow`). There `Right`
  carries `!(i >= n) ==> v[i] === 0`, the form `logic.facts.flow.named`
  gives such an operand, and `Or::Right @ b` binds `b` to a proof of that.
- **A chain nests.** `p || q || r` is `Or(Or(p, q), r)`, as the operator
  associates to the left, so `Or::Left @ h` gives `h: @(p || q)`, which
  matches again.
- **Holes are unchanged.** `_` reads `p || q` as `logic.hole.fact` says for
  `||`, in either spelling, and this RFC adds no step to it. Every other
  declared proposition is opaque to it: it never matches a proof of one.

`Or` costs the kernel nothing. The kernel already has the disjunction; std's
declaration is its readable twin (`core.check.bound`, RFC 0065), checked to
be the same proposition, and `match` uses the elimination rule the kernel
has. The twin's arms are matched to the kernel's by position.

### Parts

The *parts* of a condition are the operands of the `&&` chain that is the
final expression of the arm's block, read as `logic.facts.flow` reads a
chain (without regard to associativity). A parenthesized operand is one
part; a named operand `(h: c)` (`logic.facts.flow.named`) is the part `c`,
and `h` names its proof in later parts; a comparison chain is one part.
`@ (p1, .., pn)` with two or more proofs builds an arm from one proof per
part; the proof pattern gets the same form:

```
match r {
    Reachable::Same @ eq => ..,                // eq: @(from === to)
    Reachable::Via(m) @ (step, rest) => ..,    // step: @transition(from, m)
                                               // rest: @Reachable(m, to)
}
```

`@ h` and `@ (h)` keep meaning the whole condition, which for an arm with
one part is that part. Two or more proofs or
names for an arm with another number of parts is P0293 (a new code). Parts are exactly
the constructor's proof arguments, so build and match need nothing in
between.

**Dependent parts.** Under RFC 0042 a later operand may use an earlier
named one: `(e: n % 2 === 0) && half(n) #(e) === k`. In the core the
constructor's part arguments form a telescope, so part 2's type mentions
part 1's variable. The whole condition, as `logic.facts.flow.named` writes
it, is `c && (c ==> d)`. Elaboration converts between the two: from the
parts `p1: c, p2: d[p1]` it builds `And.intro p1 (fun x => p2)`, which
checks because `d[x]` and `d[p1]` are convertible by definitional proof
irrelevance (both kernels have it); from a whole proof it takes `p1` as
the left projection and `p2` as the right applied to `p1`. A proof that
search found for a later part, using the earlier part's fact, refers to
the constructor's variable for that part.

### Where a self-reference may stand

Only as a whole part, or a whole part under `forall` binders and right
sides of `==>` (strictly positive positions), and only in the final
expression of the arm's block:

```
prop Acc(x: Nat) {
    Intro => { forall |y: Nat| y < x ==> Acc(y) }        // allowed
}
prop Bad(n: Nat) { Flip => { Bad(n) ==> n === 0 } }     // P0239: negative
prop Either(n: Nat) { E => { Either(n + 1) || n === 0 } } // P0239: under ||
```

`||`, `exists` and other propositions would be nested occurrences. The
kernels admit one only when its arguments do not mention the arm's own
variables, which a recursive relation's nearly always do, and each
has a direct spelling: two arms in place of `||`, a witness in place of
`exists`. A self-reference never appears in a witness's type (make it a
part), in its own arguments, in a parenthesized part or in a `let` of the
arm's block. Type parameters pass unchanged (`.uniform`), as for logical
types, and an index's type mentions no other index, so the match below
never needs heterogeneous equality. P0239, today "a logical type that
refers to itself where it cannot", covers propositions too; its page
gains the cases and its title becomes "a declaration that refers to
itself where it cannot".

**No mutual propositions** (`.mutual`, decision D5, decided). `Even`/`Odd` written in
terms of each other is P0239, as a cycle of logical types is under RFC
0031. One family with an index says the same thing
(`single-family-parity.accept`). Mutual blocks can come later for types and
propositions together. A generic proposition `R<T: Tr>` whose arm uses a
member of `Tr` is admitted over the bound's interface, so an implementation
of `Tr` whose member mentions `R<Foo>` makes no cycle in `R`; whether that
member's own definition is well founded is the implementation's question
(RFC 0044), not this rule's.

### The core

```
// `Reachable`, as the kernel holds it, written as Rust
Inductive {
    name: "Reachable",
    params: [],                          // passed unchanged by every self-reference
    indices: [from: State, to: State],   // new: may change in a self-reference
    sort: Prop,                          // new: until now always `Type`
    ctors: [
        Same { from, to, eq: @(from === to) },
        Via  { from, to, middle: State, step: @transition(from, middle), rest: @Reachable(middle, to) },
    ],                                   // each proves `Reachable(from, to)`
}
```

What the kernel adds, against what it has for logical types:

| | Today, for logical types | Added |
|---|---|---|
| Arguments of the declaration | parameters, unchanged in every self-reference | indices, which may change |
| What is declared | a type | also a proposition |
| Elimination | into any type | for a proposition, only into propositions |
| `Or` | built in | nothing |
| Trusted axioms | | none |

It generates one rule for using a proof, which `match` and recursion both
compile to:

```
// The one way to use a proof of `Reachable`, generated by the kernel
logic fn Reachable::rec(
    goal: |from: State, to: State, h: @Reachable(from, to)| -> Prop,
    same: |from, to, eq: @(from === to)| -> @goal(from, to, Reachable::Same @ eq),
    via:  |from, to, middle, step: @transition(from, middle), rest: @Reachable(middle, to),
           ih: @goal(middle, to, rest)|            // `goal`, already proved for `rest`
          -> @goal(from, to, Reachable::Via(middle) @ (step, rest)),
    a: State, b: State, h: @Reachable(a, b),
) -> @goal(a, b, h)
```

- **Parameters and indices.** Type parameters (with the interfaces of
  their bounds, as a generic logic fn takes them) and the value parameters
  before the first one that some self-reference changes are parameters;
  the rest are indices. `Reachable` has no parameters, since `from` comes
  first and changes.
- **Constructors.** One per arm: parameters, the indices as the
  constructor's own variables, the witnesses, one proof per part. The
  conclusion is always the family at those variables; the source has no
  way to write a specialized conclusion, an arm says it with an equality.
- **Admission.** Lean 4's rules for an inductive family in `Prop`, with no
  nested or mutual occurrences (the source rules above never produce one): uniform parameters, strict positivity, and
  index arguments of self-references that do not mention the family. The
  Lean adapter hands the declaration to Lean's kernel; the Rust kernel
  grows indices, `Prop` targets and the positivity check with indices.
- **Elimination only into `Prop`** (D2, decided). The recursor's `goal` is a
  proposition about the indices and the proof. Because it only ever yields a proof, and
  any two proofs of one proposition are the same, the Rust kernel needs no
  rule for computing with it. Lean would let a few
  propositions eliminate into `Type` (syntactic subsingletons such as a
  one-arm proposition whose parts are all proofs); Proverb never does,
  because `logic.prop.match.proof` already says a match on a proof yields
  a proof (`subsingleton-into-value.reject`). Where Lean's recursor has a
  universe parameter the adapter fixes it at 0, so the two kernels agree
  on one recursor type. The empty match on a proof of a proposition with
  no arms is a `Prop`-motive elimination into `False`, then `False.elim`
  (`logic.unreachable`); the revision of `logic.prop.match.proof` names
  this case.
- **Opaque propositions** (`prop Dead(k: Lifetime);`) are unchanged: the
  sealed definition of RFC 0063. `prop P {}` is a family with no
  constructors.

### Elaboration

- **Build.** `R::Arm(w..) @ (p1, .., pn)` is the constructor applied to the
  parameters and indices of the expected proposition, the witnesses and the
  parts. `@ h` with a whole condition of several parts is converted to
  parts as above.
- **Match.** A match on `h: @R(a1, .., ak)` (indices `a`) is `R.rec` with
  the motive `fun i.. _ => i1 === a1 ==> .. ==> Goal`, applied to `h` and
  `rfl`s. Each minor premise receives the constructor's index variables,
  witnesses, parts and the index equalities, and substitutes the
  equalities everywhere, in the witnesses' types and the parts' types
  alike, so that every name the arm binds is at the matched arguments,
  as the source says. This is one rule for every match, whatever the index
  arguments are (`R(n, n)`, `R(f(x), b)`).
- **Induction.** A logic fn with structural recursion on a proof parameter
  `h: @R(a..)` (`logic.fn.total.prop`) compiles as Lean 4 compiles
  structural recursion over an inductive predicate: one `R.rec` on `h`
  whose motive is `fun i.. _ => forall (every other parameter),
  i1 === a1 ==> .. ==> Result`. Generalizing every other parameter gives an
  induction hypothesis for any arguments a recursive call passes
  (accumulators, a different `c` in `trans`). The recursor's
  `R.below`-style hypotheses, one per self-reference part and nested for
  parts of parts, are in scope wherever the body matches `h` or a smaller
  name, so a match need not be at the top of the body (after `let`s, under
  `if`). A recursive call on a smaller name is the hypothesis for that
  part, instantiated at the call's other arguments with `rfl` for the
  equalities. The termination rule reads names, never proofs: a call on a
  proof computed from a part, or found by search from `@ h`, is P0312.
- **Exists.** `exists |x: T| P` is `Exists<T>(|x: T| P)` with arm
  `Witness(x: T) => { p(x) }`, built and matched by these rules.
  `logic.choice`'s `choose` would need an axiom over this `Prop`-only
  `Exists`; it stays unbuilt, and this RFC adds no trust for it.

### Proof search

Unchanged. `Or` keeps what `logic.hole.fact` says for `||`. Search treats
every other `R(args)` as an atom: a proof of it in scope is a
fact it can pass, and it never builds a declared proposition, opens one, or
tries its arms. The `@` part of a build is always written
(`logic.prop.build`); a hole inside one part is filled as any hole is, and
named parts are facts in scope. Automatic arm unfolding stays the open
question of `issues/proposition-arm-unfolding.md`.

## Changes to decided examples

One decided example changes its text, because D3 rejects what it declares.
In `litmus/logic-prop/recursive-propositions-erase.accept.prvb`:

```
prop Choice(n: Nat) { Again => { (n === 0) || Choice(n) } }         // today: accepted
prop Choice(n: Nat) { Stop => { n === 0 }  Again => { Choice(n) } } // proposed: the same proposition
```

`recheck_choice` in the same file then matches both arms, where it now takes
the one arm apart with `let`. The kernels could admit this one `Choice`, since `n` never changes. They
reject `(n === 0) || Choice(n - 1)`. Keeping D3 gives one rule a reader can
apply without knowing which of the two they wrote.

Six rejected examples stay rejected and change their code to P0239, which
says how to write the declaration. Today's codes describe a missing
feature or a general type error:

| Example | Today | Proposed |
|---|---|---|
| `litmus/logic-prop/declared-props-arm-evidence-variant-3.reject.prvb` | P0200 | P0239 |
| `litmus/logic-prop/recursive-props-positive.reject.prvb` | P0200 | P0239 |
| `litmus/logic-prop/recursive-props-positive-variant-2.reject.prvb` | P0200 | P0239 |
| `litmus/logic-prop/recursive-props-positive-variant-4.reject.prvb` | P0300 | P0239 |
| `litmus/logic-prop/recursive-props-positive-variant-5.reject.prvb` | P0300 | P0239 |
| `litmus/logic-prop/recursive-props-positive-variant-6.reject.prvb` | P0300 | P0239 |

Two rejected examples of a witness that leaves a match,
`litmus/logic-prop/declared-props-arm-evidence-variant-6.reject.prvb` and
`litmus/logic-prop/declared-props-arm-evidence-variant-10.reject.prvb`,
expect P0200, while `litmus/logic-prop/witness-leaves-proof.reject.prvb`
expects P0232 for the same mistake. All three become P0232, whose page then
covers every match on a proof that produces a value, witness or not.
`litmus/values-match/nested-constructor-not-binding-variant-4.reject.prvb`
writes the pattern `None` for a `Nat` witness and expects P0300; it becomes
P0200, the type mismatch it is. These files
change in the build, after the owner accepts.

## Rules

| Rule | Examples |
|---|---|
| `logic.prop.or` | `litmus-packages/inductive-propositions/or-split.accept.json`, `litmus-packages/inductive-propositions/or-build.accept.json`, `litmus-packages/inductive-propositions/or-same-as-operator.accept.json`, `litmus-packages/inductive-propositions/or-chain.accept.json`, `litmus-packages/inductive-propositions/or-right-knows-left-failed.accept.json`, `litmus-packages/inductive-propositions/or-missing-arm.reject.json`, `litmus-packages/inductive-propositions/or-into-value.reject.json` |
| `logic.prop.decl.parts` | `litmus-packages/inductive-propositions/parts-dependent.accept.json`, `litmus-packages/inductive-propositions/parts-dependent-order.reject.json`, `litmus-packages/inductive-propositions/parts-grouped.reject.json`, `litmus-packages/inductive-propositions/self-reference-in-parentheses.reject.json` |
| `logic.prop.build.parts` | `litmus-packages/inductive-propositions/reachable-build.accept.json`, `litmus-packages/inductive-propositions/build-parts-count.reject.json` |
| `logic.prop.match.parts` | `litmus-packages/inductive-propositions/parts-dependent.accept.json`, `litmus-packages/inductive-propositions/reachable-le.accept.json`, `litmus-packages/inductive-propositions/reachable-trans.accept.json`, `litmus-packages/inductive-propositions/match-parts-count.reject.json` |
| `logic.prop.decl.recursive` | `litmus-packages/inductive-propositions/forall-part.accept.json`, `litmus-packages/inductive-propositions/reachable-build.accept.json`, `litmus-packages/inductive-propositions/single-family-parity.accept.json`, `litmus-packages/inductive-propositions/self-reference-in-argument.reject.json`, `litmus-packages/inductive-propositions/self-reference-in-parentheses.reject.json`, `litmus-packages/inductive-propositions/self-reference-in-witness.reject.json`, `litmus-packages/inductive-propositions/self-reference-negative.reject.json`, `litmus-packages/inductive-propositions/self-reference-under-exists.reject.json`, `litmus-packages/inductive-propositions/self-reference-under-not.reject.json`, `litmus-packages/inductive-propositions/self-reference-under-or.reject.json` |
| `logic.prop.decl.uniform` | `litmus-packages/inductive-propositions/generic-uniform.accept.json`, `litmus-packages/inductive-propositions/single-family-parity.accept.json`, `litmus-packages/inductive-propositions/generic-varies.reject.json` |
| `logic.prop.decl.mutual` | `litmus-packages/inductive-propositions/mentions-other.accept.json`, `litmus-packages/inductive-propositions/single-family-parity.accept.json`, `litmus-packages/inductive-propositions/mutual-even-odd.reject.json` |
| `logic.fn.total.prop` | `litmus-packages/inductive-propositions/induction-applied.accept.json`, `litmus-packages/inductive-propositions/induction-depth-two.accept.json`, `litmus-packages/inductive-propositions/reachable-le.accept.json`, `litmus-packages/inductive-propositions/reachable-trans.accept.json`, `litmus-packages/inductive-propositions/induction-on-derived.reject.json`, `litmus-packages/inductive-propositions/induction-on-whole.reject.json` |
| `core.decl.prop` | `litmus-packages/inductive-propositions/no-arms-absurd.accept.json`, `litmus-packages/inductive-propositions/reachable-build.accept.json`, `litmus-packages/inductive-propositions/subsingleton-into-value.reject.json` |
| `logic.prop.match.proof` | `litmus-packages/inductive-propositions/no-arms-absurd.accept.json`, `litmus-packages/inductive-propositions/subsingleton-into-value.reject.json` |
| `logic.prop.build` | `litmus-packages/inductive-propositions/reachable-build.accept.json`, `litmus-packages/inductive-propositions/build-parts-count.reject.json` |
| `logic.prop.match` | `litmus-packages/inductive-propositions/reachable-le.accept.json`, `litmus-packages/inductive-propositions/match-parts-count.reject.json` |
| `logic.prop.exists` | `litmus-packages/inductive-propositions/exists-witness.accept.json`, `litmus-packages/inductive-propositions/self-reference-under-exists.reject.json` |
| `logic.prop.forms` | `litmus-packages/inductive-propositions/or-same-as-operator.accept.json`, `litmus-packages/inductive-propositions/or-missing-arm.reject.json` |
| `logic.fn.total` | `litmus-packages/inductive-propositions/reachable-trans.accept.json`, `litmus-packages/inductive-propositions/induction-on-whole.reject.json` |
| `syntax.pattern` | `litmus-packages/inductive-propositions/parts-dependent.accept.json`, `litmus-packages/inductive-propositions/match-parts-count.reject.json` |
| `ops.pat.bind` | `litmus-packages/inductive-propositions/parts-dependent.accept.json`, `litmus-packages/inductive-propositions/match-parts-count.reject.json` |
| `mod.prelude` | `litmus-packages/inductive-propositions/or-split.accept.json`, `litmus-packages/inductive-propositions/or-into-value.reject.json` |
| `core.check.bound` | `litmus-packages/inductive-propositions/or-same-as-operator.accept.json`, `litmus-packages/inductive-propositions/or-missing-arm.reject.json` |
| `core.syntax.decls` | `litmus-packages/inductive-propositions/reachable-build.accept.json`, `litmus-packages/inductive-propositions/subsingleton-into-value.reject.json` |
| `core.decl.inductive` | `litmus-packages/inductive-propositions/reachable-build.accept.json`, `litmus-packages/inductive-propositions/self-reference-negative.reject.json` |

Rejections at the core (a declaration with a negative self-reference, a
changed parameter, a recursor applied with a motive into `Type`) are
checked by the kernels and come as generated `litmus-core/` requests with
the Lean build, since `litmus-core/` is exported from the model and is not
written by hand. Until then `core.decl.prop`'s source-level rejection is
`subsingleton-into-value.reject`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None for types. A proposition's type parameters follow `types.logical.recursive.uniform`'s shape. |
| Contracts, logic and proofs | Declared propositions, recursive ones included, become checkable; `p \|\| q` can be split by hand; `exists` gets its representation; recursive lemmas over proofs. Proof patterns gain `@ (h1, .., hn)`. |
| Ownership and permissions | None. Proofs carry no permission. |
| Erasure and runtime behavior | None: proofs and propositions erase. |
| Modules, compilation and caching | A proposition is admitted once per declaration, after the logic fns its arms use (`Reachable` after `transition`). Std's are admitted when std is checked at compiler build. `Or` and `Exists` join the standard names of `mod.prelude`. Each match adds one equality per index to its motive; the build records the cost with `cargo xtask bench`. |
| C interoperability | None. |
| Diagnostics | P0239 extended to propositions (title and page). New P0293: wrong number of parts, with a help line naming both forms. P0312 for a non-structural recursive call on a proof, as for logical types; its page gains a section on termination, which RFC 0031 also uses. P0232 covers every value taken out of a match on a proof. |
| Trust model and Lean model | No new trust: admission and recursors are kernel-checked; Lean's kernel is the reference. `choose` stays unbuilt. The Rust kernel gains indices, `Prop` as a target, and a recursor that only proves. `Or` adds nothing to it. |

## Alternatives

- **Encode each proposition with no kernel change** (D1, option B, not
  chosen). `Reachable(a, b) := forall (P: State -> State -> Prop),
  (forall x y, x === y ==> P(x, y)) ==> (forall x y m, transition(x, m) &&
  P(m, y) ==> P(x, y)) ==> P(a, b)`, built and matched by generated terms.
  It adds no kernel form, but every proposition carries generated
  machinery in elab, case analysis needs the pairing trick, terms grow with
  the number of arms, and neither kernel checks positivity.
- **Large elimination where Lean allows it** (D2, option B, not chosen).
  Matches Lean exactly, but contradicts `logic.prop.match.proof` and gives
  the Rust kernel Lean's subsingleton test to reproduce.
- **Nested self-references** (D3, option B, not chosen): under `||`,
  `exists` or another proposition. Lean rejects nearly every useful case,
  and each has a direct spelling.
- **A generated induction principle** (D4, option B, not chosen): `Reachable::induct`
  with an explicit motive, in place of structural recursion. Nameable, but
  a second way to do what recursion on a part already does, and it exposes
  motive syntax the language does not have.
- **Mutual propositions now** (D5, option B, not chosen): the kernels need mutual
  blocks, which RFC 0031 also deferred. Better added for types and
  propositions together.
- **A special form for splitting `||`**, or letting the hole split it. A
  second construct for what `match` does, or search that doubles at each
  `||`. The owner chose the match.
- **A short form for one arm**, `prop P(x: T) { cond }` with an arm named
  `Default`. A `logic fn` returning `Prop` already says a condition with no
  witness, and one returning `exists |x: T| ..` a condition with one. Only a
  recursive proposition with one arm needs `prop`, and `let P::Arm @ h = p;`
  already takes it apart. The short form would add a name the declaration
  does not show, and look like a `logic fn` while being used differently.
- **Parts named only through search** (keep `@ h` only): no syntax change,
  but no termination rule could point at the smaller proof, and the parts
  of a proof would be facts nobody can name.

## Prior art

Lean 4 inductive families in `Prop`, their recursors, and structural
recursion compiled through `below`; its subsingleton elimination is not
adopted. Coq's `Inductive ... : Prop` with its sort-elimination
restriction (the same `Prop`-only default with the singleton exception).
Dafny's `least predicate`, which gives least fixed points with induction
by recursion on the predicate's derivation. F*'s inductive propositions.

## Unresolved questions

Decisions D1 to D5 are in
[inductive-propositions](../../issues/inductive-propositions.md). The owner
decided all five on 2026-12-13, each as recommended, and the arms of `Or`
on 2026-12-23; the rules state them. D6, the change to the `Choice` example,
was decided as proposed when the owner accepted this RFC on 2026-12-23.

Implementation sequence, model first; it lands after acceptance:

1. The Lean model: the CoreSpec relations for declarations with indices
   and `Prop` targets, the request format and the adapter (universe fixed
   at 0), exported `litmus-core/` cases including the core-level
   rejections, and the chapter 13 corpus.
2. The Rust kernel: families with indices, `Prop`-only recursor, the
   positivity check with indices; differential tests against Lean on fixed
   and random families.
3. The parser and grammar chapter: the `@ (..)` proof pattern; the
   `unparsed` markers come off.
4. Types and the typed tree: `prop` with arms, parts, P0239/P0293.
5. Elaboration: build, match with index equalities, structural induction,
   `Or` and `Exists`; `bench` records before and after.
6. The chapter 5 programs of `litmus/logic-prop/` that wait on declared
   propositions and the chapter 70 package cases run.
