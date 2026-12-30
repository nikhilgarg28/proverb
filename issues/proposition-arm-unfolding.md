# A public view of a declared proposition

- **Kind:** design
- **Status:** open
- **Blocks:** automatic unfolding of declared proposition arms
- **Rules:** `logic.prop.decl`, `logic.prop.build`, `logic.prop.match.proof`, `logic.eq.replace`, `logic.unfold.application`

## The reusable library shape

A sorting signature can expose its quantified guarantee directly. A caller
who holds its proof `h` specializes it by writing `h(i, j, bounds)`. Here
`bounds` proves `i <= j && j < s.len()`. Using `<=` includes the same-index
case, so this form assumes the comparison is reflexive. Use `i < j` if that
extra guarantee is unnecessary or the relation is strict.

For example, the sorted result can be named `s` and its guarantee can be
named `pairs` in the signature.

```proverb
gives(pairs: @(forall |i: Nat, j: Nat|
    (i <= j && j < s.len()) ==> s[i] <= s[j]))
```

At the call, `let s # pairs = sort(input);` binds the returned sequence and
the proof. With suitable bounds, `pairs(i, j, bounds)` is a proof of the
comparison for those indices. This uses a proof value as a function.

A named `Sorted` is useful when many signatures talk about the same invariant,
when an API needs to carry the invariant between calls, or when a library
wants to expose selected ways to use it. One possible library spelling follows.
These examples describe the interface under discussion, including features the
compiler does not support together yet.

```proverb
pub prop Sorted<A: Logical + Copy>(s: Seq<A>, le: A -> A -> Prop) {
    Ordered => {
        forall |i: Nat, j: Nat| (i <= j && j < s.len()) ==> le(s[i], s[j])
    }
}

pub logic fn sorted_pairs<A: Logical + Copy>(s: Seq<A>, le: A -> A -> Prop,
    h: @Sorted<A>(s, le))
    -> @(forall |i: Nat, j: Nat| (i <= j && j < s.len()) ==> le(s[i], s[j])) {
    match h { Sorted::Ordered @ pairs => pairs }
}

pub logic fn sorted_from_pairs<A: Logical + Copy>(s: Seq<A>, le: A -> A -> Prop,
    pairs: @(forall |i: Nat, j: Nat| (i <= j && j < s.len()) ==> le(s[i], s[j])))
    -> @Sorted<A>(s, le) {
    Sorted::Ordered @ pairs
}
```

`sorted_pairs(s, le, sorted)(i, j, bounds)` gives the comparison at the two
selected indices. The relation parameter lets the same proof interface work
for ascending, descending or key order and keeps capture identity explicit.
A proof for one relation does not transfer to a different relation unless the
caller proves the required relationship. Algorithms that need transitivity or
totality can take law evidence separately or use a trait that supplies it.

A `logic fn sorted(...) -> Prop` is also enough when no constructor is needed.
Returning a `Prop` chooses a predicate. It does not assert the predicate or
make an ordinary call transparent. To give callers a proof they can apply,
write the `forall` in the result proof type, or publish a checked lemma from
`@sorted(s, le)` to that `forall`. The lemma can open the function's body in its
own authorized context. A contract can use the named form or the explicit
`forall`, depending on what clients need to see.

## What opening an arm could expose

For a concrete application, derive both directions between the proposition and
the disjunction of its arms. Each alternative existentially binds that arm's
witnesses in declaration order, with the condition in their scope. A single
arm with no witnesses is just its condition. An empty declaration gives
`False`. Derive the forward direction by exhaustive proof elimination, and
the reverse by matching the alternatives and applying the selected constructor.
The resulting value is a proof of `<==>`. Applying it never returns a witness
as a value. For a recursive proposition, expose one layer and leave references
to the original proposition in the arm conditions. That requires admitted
positive recursion and the corresponding checked elimination, independently of
any unfolding feature.

For `Sorted`, the expanded side is exactly the quantified formula in `Ordered`.
For a proposition with `At(i: Nat) => { i < s.len() && s[i] === x }`, the view
has `exists |i: Nat| i < s.len() && s[i] === x`. The two arms of a proof may
both hold, and this view does not tell a caller which witness its proof used.

## Choices for later design

- Export ordinary introduction and elimination lemmas, or an ordinary `iff`
  lemma, as a library API. This is the smallest useful starting point and lets
  the library choose exactly what it exposes. It adds some source boilerplate.
- Provide a built-in expression to synthesize the same one-layer equivalence
  when allowed. `unfold!(P(args))` is a possible spelling, but RFC 0008 currently
  gives `unfold!` on functions the different result `===`. A distinct expression
  would make the difference visible. The access rule needs a decision too.
  One option is to require visibility of the full arm interface, and keep public
  views of hidden structure as an explicit exported lemma.
- Produce `===` at `Prop` for all propositions. Checked ordinary-function body
  equations can use reflexivity inside their sealed definition package. The
  general equivalence between a recursive inductive proposition and its one-step
  view does not give that equality by reflexivity. Adopting a general conversion
  from `<==>` to `===` would require its own trust and substitution decision.

Start with library lemmas and, if automatic opening is added, return the checked
one-layer `<==>`. Preserve exact type arguments, relation and captured values.
Keep default logical comparison opaque, and use the resulting evidence explicitly
through proof application or the proposition rewrite rule. Publishing a view
need not publish unrelated helper bodies or enable arbitrary substitution in
value indices. Proof production and application erase in both profiles.

## Log

### 2026-12-04, PR #66

The owner asked how unfolding proposition arms could support generically
reusable library predicates, and suggested exposing the sorted quantifier
directly. Recorded both interfaces and the more general arm-view options.
No new syntax, visibility rule or trust requirement is accepted by this sketch.


### 2026-12-04, one-layer reference lemma

`lean/Proverb/PropositionFixedPoint.lean` verifies the inductive one-layer
equivalence constructively. Given evidence that the layer maps proofs of a
family to proofs of another family, its least closed family can be introduced
from one layer or observed as one layer. The recursive positions in the
observed condition keep the same family. The indexed example checks both
the step and the retained recursive premise. Compiler admission still needs a
strict positivity check and a translation that constructs the required map.

### 2026-12-04, visible arms and recursive proof matching

The owner suggested treating proposition arms like enum variants. That matches
the existing resolver rule: the arms follow the declaration's visibility. A
test now constructs and matches a public proposition's proof from another
module through an import alias, and checks rejection of a private proposition
lookup. Knowing a proof has type `@P(args)` supplies the declaration and its
arms. An arbitrary proposition value `p: Prop` or proof of opaque `p` has no
such named interface. A match still produces a proof and scopes its witnesses
within the selected arm.

The compiler uses the checked one-layer construction for the represented
self-recursive arm shapes. Source matching does not expose unrelated logical
bodies or add an implicit unfolding rule. The automatic arm-view proposal
and `Seq`-based examples remain deferred.
