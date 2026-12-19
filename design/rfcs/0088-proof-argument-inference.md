# RFC 0088: Logic-call parameters found from proof arguments

- **Status:** proposed
- **Issue:** issues/proof-argument-inference.md
- **Supersedes:** none

## Summary

A call of a logic fn may leave out type and logical generic arguments that
its proof arguments determine. The type checker finds them, by matching each
proof parameter's proposition against the argument's proposition as
written. The matching is first-order and syntactic, on the resolved source:
the two propositions are compared part by part, no definition is unfolded
and nothing is searched. What it finds is passed on as if it were written
in the call.

```
pub logic fn exact<T: ExactEquiv, a: T, b: T>(h: @(a == b)) -> @(a === b) { .. }

logic fn f(x: Point, y: Point, h: @(x == y)) -> @(x === y) {
    exact(h)        // T = Point, a = x, b = y, read off h: @(x == y)
}
```

Depends on: RFC 0084 (`std::logical::exact`, `gen.std.exact-equiv.helper`)
for the motivating helper, and RFC 0063 (sealed logic fns), which is why
matching stops at the written form. Neither is needed for the rule itself.

Elaboration already finds a left-out *logical* parameter this way, but no
rule states it, and it matches lowered terms. It also finds a *type*
parameter fixed only by a proof, but only after type checking has finished.
At that point a bound on that type (`T: ExactEquiv`) has no implementation
selected, so the call fails with P0300. This RFC:

1. states the inference as rules (`logic.call.infer`,
   `logic.call.infer.proposition`, `logic.call.infer.agree`);
2. moves all of it, types and values, into type checking, on the written
   propositions. A bound on a type found from a proof is then resolved and
   diagnosed like any other bound (P0225 when unmet), and elaboration's
   matching for logic calls goes away;
3. treats a disagreement between two places that find one parameter as an
   equality obligation at the call, as `fn.contract.determined` and
   `perm.index-eq` already do for permission indices, and gives a
   parameter that nothing determines its own error, P0281.

RFC 0084, already accepted, depends on this inference: its decided
examples `gen-exact-equiv/rewrite-helper.accept` (`exact(h)` finds `T`) and
`gen-exact-equiv/helper-needs-exact.reject` (P0225 for a found `T`) assume
it. This RFC supplies the rule they rely on.

Accepting authorizes these rules and their build. The first draft's
examples were run against the RFC 0084 build branch
(`claude/rfc0084-build-members`):

- `lemma-values-from-proofs`, `call-in-proposition` and
  `written-argument-wins` check there already.
- `helper-type-from-proof` stops there with P0300 (no implementation
  selected), and `hole-argument-finds-nothing` with P0300 (a logical
  argument not determined).
- `partly-written` is P0201 there (a short generic list without defaults).
- `agreeing-by-fact` is P0312 there, and is accepted under
  `logic.call.infer.agree`.
- `disagreeing-proofs` and `written-and-found-differ` are P0312 there and
  stay P0312, now for the agreement hole.

The examples added after the second review (`written-form-only` in its new
form, `written-after-rewrite`, `expected-type-*`, `nested-call`,
`bound-variable*`) have not been run.

## Motivation

RFC 0084 adds `std::logical::exact(h)` so that a `rewrite` can turn a
`a == b` proof into the `a === b` it needs (`gen.std.exact-equiv.helper`):

```
logic fn use_it<T: ExactEquiv>(a: T, b: T, p: T -> Prop,
                                h: @(a == b), pa: @(p(a))) -> @(p(b)) {
    rewrite a => b using exact(h);
    pa
}
```

In the compiler today this is P0300. `T` appears in `exact`'s signature only in its logical
parameters' types and in `h`'s proposition. The type checker treats every
proof type as the same type (`Kind::Proof`), so it learns nothing from `h`.
It leaves `T` open and selects no implementation of `ExactEquiv`, and
elaboration then finds `T` from the proposition with no witness to pass.
The workaround is `exact<T, a, b>(h)`, which names three things the proof
already says.

The same pattern recurs for any helper over a generic proposition: the
equality lemmas of `logic.eq.use` (`sym<A, x, y>(e)`, `trans`, `subst`),
which already rely on this inference without a rule, std's lemma library
(`std::logical::or_left(h)` and its kin), and user lemmas that take their
values as logical generic parameters.

## Design

### Which parameters, and in what order

The rule covers the type and logical generic parameters of a logic fn
called anywhere: in a logic body, or in a proof position of a runtime body.
A trait member's `Self` counts as one of them, so `PartialEquiv::symm(..)`
may leave it out; a receiver or a qualified path (`T::symm(..)`) writes it.
Ordinary value parameters are not covered (Q3), and calls of runtime fns
keep their existing inference (below). Each parameter takes, in order:

1. the argument written for it. A written list may stop early, as in
   `exact<Nat>(h)`, and the parameters after it are left out;
2. what the ordinary arguments' types fix, by unification as today, and
   for a logical parameter written as a type's index, the argument's value
   (`types.param.index`);
3. what the proof arguments find for it;
4. its default (`gen.param.default`). Today a list that stops early needs
   defaults for the rest; under this rule the rest may also be found.

The type the call is expected to have is not a source. Matching against it
would make a call's meaning depend on where it stands, and `rewrite` and
`let` already let a user say the type.

A type or logical parameter with none of the four is P0281 in a logic
body. In a
runtime body a logic call with such a parameter is handled as today (the
call is written at the type its position wants and search fills the
parameter). This RFC neither states nor changes that, and the issue lists
it as a follow-up.

### Stated propositions

A proof argument contributes when it has a *stated proposition*, one that
the type checker can read without computing anything:

- a local, parameter or field declared `@(Q)`;
- a fact name, whose proposition is its condition (`if h: c`, a named
  `match` arm) or the `gives` it names;
- a call of a logic fn whose result is `@(R)`, taken at that call's
  arguments, including generic arguments this rule found for it;
- `prove!(Q)`;
- a block whose last expression is one of these.

Anything else contributes nothing. That includes `_`, `unfold!(..)`, a
`match` or `if` expression, an `Arm(..) @ p` construction, a closure and a
cast. Such an argument is still checked against its parameter once the
parameters are known, exactly as today. A `_` argument is searched for only
then, so `chain(_, q)` finds `b` and `c` from `q`, and `a` must be written.

### Matching

For each proof argument with a stated `Q`, from left to right, the type
checker matches `P`, the parameter's proposition with the parameters still
unknown, against `Q`. Both are the source terms with names resolved, the
same trees the type checker already checks. Matching walks them in step:

- An operator, a call of the same fn, a constructor, a field access, a
  literal and a quantifier each match one of the same kind and name, part
  by part. `==` matches `==` whatever the type, so `a == b` at `T` meets
  `x == y` at `Nat`, although the two lower to different Core terms.
- A variable bound by a quantifier in `P` matches the one at the same
  place in `Q`.
- Before matching, the call's written value arguments are put into `P` for
  the callee's value parameters. An application whose head is not a fn
  name, such as `p(i)` with `p` a parameter, matches only an application
  of the same written head.
- A parameter `v` met in `P` is found as the term `t` at the same place in
  `Q`, unless `t` mentions a variable bound inside `Q`, or anything else
  not in scope at the call (a local bound inside a block argument, a field
  of a value the call does not have). A field's stated proposition is read
  with the receiver's place put in for `self`. A type parameter is
  then found by unifying `v`'s type with `t`'s, by the type checker's
  ordinary unification and with no conversion in between. A logical
  parameter is found as `t` itself.
- Anything else ends the match at that place and finds nothing there. That
  includes a definition that would need unfolding, a different operator, and
  a `rewrite` in force. A mismatch is never an error by itself: once the
  parameters are known, the instantiated call is checked as today, along
  the rewrites in force (`logic.rewrite.compare`), and only then can it be
  P0312.

A found logical value is a term built in the caller's scope and is
recorded as the call's generic argument. The type checker holds it as it
holds a written logical argument (`Kind::ArgTerm` names a written node
today; a found term needs a source subterm with the substitution that
puts it in the caller's scope). Where the parameter is also a type's index
in the callee's signature, `types.param.index` still allows only a
variable, a named constant or a literal there, so a found expression is
not used for it and the parameter must be written. The call then proceeds as if the value were written, with the conversions a
written argument would get. For example a `Nat` term found for an `Int`
parameter is that `Int`, as at any call. Once the types are found, the
call's bounds are resolved as for any generic call. An unmet bound is
P0225.

The proposition stays outside type identity (`types.logical`). Two proof
types still unify with each other. The stated proposition is side
information that the type checker keeps for each proof-typed local and
call, and it is only read here.

### Agreement

Where a parameter is fixed at more than one place, the first value in the
order above stands: written, else from the ordinary arguments, else from
the leftmost proof argument. For a type parameter a second place is
ordinary unification, and a clash is the existing P0200. For a logical
parameter each later place `t` gives the obligation `t === v`, with `v`
the value that stands, at the parameter's type (a `Nat` term at an `Int`
parameter is converted as a written one is). It is discharged as a hole. This is
what `fn.contract.determined` does when a call fixes a permission's index
twice, and what `perm.index-eq` does for a passed permission. The proof
argument is then checked against its parameter along those equalities.
This is an exception to `logic.eq.use` ("an equality is used through
library lemmas, not by the checker"), the same one `perm.index-eq` makes
for permissions, and the RFC lists `logic.eq.use` as revised.

```
logic fn chain<a: Int, b: Int, c: Int>(h1: @(a < b), h2: @(b < c)) -> @(a < c) { _ }

logic fn ok(x: Int, y: Int, z: Int, p: @(x < y), q: @(y < z)) -> @(x < z) {
    chain(p, q)                      // a = x, b = y, c = z
}
logic fn via(w: Int, x: Int, y: Int, z: Int, e: @(x === y),
             p: @(w < x), q: @(y < z)) -> @(w < z) {
    chain(p, q)                      // b = x; the hole `y === x` is proved by e
}
logic fn clash(w: Int, x: Int, y: Int, z: Int, p: @(w < x), q: @(y < z)) -> @(w < z) {
    chain(p, q)                      // P0312: no fact proves `y === x`
}
```

Where the two propositions differ anywhere other than at a parameter's
place, such as `<` against `<=`, matching finds nothing there, and the
instantiated call is checked as today (P0312 if it fails).

### Not determined

```
logic fn pos(n: Int) -> Prop { 0 < n }
logic fn widen<a: Int>(h: @(0 < a)) -> @(0 <= a) { _ }
logic fn hidden(x: Int, p: @(pos(x))) -> @(0 <= x) {
    rewrite pos(x) => unfold!(pos(x));
    widen(p)                         // P0281: `pos(x)` is not `0 < _` as written
}
logic fn keep<a: Int>(h: @(pos(a))) -> @(pos(a)) { h }
logic fn shown(x: Int, p: @(pos(x))) -> @(pos(x)) {
    keep(p)                          // a = x: a call of `pos` meets a call of `pos`
}
```

The fix for `hidden` is `widen<x>(p)`: once `a` is written, `p` is compared
with `0 < x` along the rewrite in force. Without the `rewrite`, `pos` is
sealed at the call and `widen<x>(p)` would be P0312 instead. P0281 names the parameter and the proof arguments that
were matched without mentioning it at a matching place.

### Relation to existing rules

- `fn.contract.determined` says which generic parameters of a function
  with `needs`/`gives` a call's ordinary argument types determine, counting
  only places "outside any associated type and any operator". That
  restriction is about types, whose indices are only variables, named
  constants and literals (`types.param.index`), so an operator there could
  not be undone. Here both sides are written terms and an operator is
  matched as itself, so `a + 1` against `x + 1` finds `a = x`. The two
  rules share the precedence of written values and the treatment of
  disagreement.
- `logic.eq.use` lists lemmas whose calls rely on this inference (`sym(e)`
  finds `x` and `y` from `e`). This RFC makes that a stated rule.
- `logic.rewrite.compare` still applies after the parameters are found: a
  written proof is compared with its parameter along the rewrites in
  force. Only the finding ignores them.

### What changes in the compiler

- **Type checker** (`crates/types`): keep the stated proposition of each
  proof-typed local, parameter, field and call result, and run the
  matching at each logic call with left-out generic arguments. Record
  found values as the call's generic arguments.
- **Elaboration** (`crates/elab`): use the recorded arguments, and remove
  its own matching for logic calls (`first_order_match` in
  `from_typed/logic.rs`). Its matching for calls of runtime fns and
  accessors (`call_indices` in `from_typed.rs`) stays: those calls are
  outside this rule. Emit the agreement equalities as holes, and check the
  argument along them.
- **Lean model**: the type-checking reference gains the same matching and
  records found arguments. Its tests plant the mistakes the rules forbid:
  matching through a definition, taking the later of two values, finding
  a term that mentions a bound variable or is out of scope, and skipping
  an agreement hole. The last is what keeps a wrong finding from being an
  unsound acceptance.

## Rules

`logic.eq.use` is revised: the checker uses the agreement equalities of
`logic.call.infer.agree`. The other three rules are new. RFC 0084's
`gen-exact-equiv/rewrite-helper.accept` and
`gen-exact-equiv/helper-needs-exact.reject` also exercise
`logic.call.infer`.

| Rule | Examples |
|---|---|
| `logic.call.infer` | `litmus/logic-call-infer/helper-type-from-proof.accept.prvb`, `litmus/logic-call-infer/lemma-values-from-proofs.accept.prvb`, `litmus/logic-call-infer/written-argument-wins.accept.prvb`, `litmus/logic-call-infer/partly-written.accept.prvb`, `litmus/logic-call-infer/expected-type-written.accept.prvb`, `litmus/logic-call-infer/expected-type-unused.reject.prvb` |
| `logic.call.infer.proposition` | `litmus/logic-call-infer/call-in-proposition.accept.prvb`, `litmus/logic-call-infer/nested-call.accept.prvb`, `litmus/logic-call-infer/bound-variable-outside.accept.prvb`, `litmus/logic-call-infer/written-after-rewrite.accept.prvb`, `litmus/logic-call-infer/written-form-only.reject.prvb`, `litmus/logic-call-infer/hole-argument-finds-nothing.reject.prvb`, `litmus/logic-call-infer/bound-variable.reject.prvb` |
| `logic.call.infer.agree` | `litmus/logic-call-infer/agreeing-by-fact.accept.prvb`, `litmus/logic-call-infer/disagreeing-proofs.reject.prvb`, `litmus/logic-call-infer/written-and-found-differ.reject.prvb` |
| `logic.eq.use` | `litmus/logic-call-infer/agreeing-by-fact.accept.prvb`, `litmus/logic-call-infer/nested-call.accept.prvb`, `litmus/logic-call-infer/disagreeing-proofs.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The type checker matches proof arguments' stated propositions and finds type and logical generic arguments from them. The proposition stays out of type identity. Bounds on types found this way resolve at type checking. |
| Contracts, logic and proofs | A logic call may leave out generic arguments its proof arguments determine. Calls that check today keep their meaning, except that one whose written argument and proof disagree, rejected today with P0312, is accepted if search proves the two agree. That makes `logic.eq.use` revised (the checker uses these equalities). Matching never unfolds or searches. |
| Ownership and permissions | None. A permission is not a proof argument here, and `perm.index-eq` is unchanged. |
| Erasure and runtime behavior | None: logical parameters and proofs are erased. |
| Modules, compilation and caching | None. The matching is local to the call and reads only signatures. |
| C interoperability | None. |
| Diagnostics | New P0281, with a page and a rendered-text test. A call that fails today with P0300 or as unsupported for these reasons gets P0281, P0225 or the P0312 of an agreement hole. |
| Trust model and Lean model | The kernel still checks the elaborated call, so a wrong finding can only cause a rejection, never an unsound acceptance. The Lean model of type checking gains the matching. |
| Compile time | One walk of two proposition trees per proof argument of a logic call with left-out arguments. Elaboration's matching is removed, so the total work does not grow. |

## Alternatives

- **Split the work: types in the type checker, values in elaboration.**
  This was the first draft. The two stages would match different trees:
  `==` at `Nat` lowers to Core `Eq`, while the callee's `a == b` at `T`
  lowers to the trait's relation, so the type checker would find `T` and
  elaboration would then fail to find `a` and `b`. Two matchers would also
  need to agree on every other form.
- **Elaboration only.** Elaboration would find types too, and ask the type
  checker to select an implementation afterwards. That moves part of trait
  resolution out of the type checker, against the owner's standing rule.
- **Keep explicit arguments** (`exact<T, a, b>(h)`). This needs no change,
  but it repeats what the proof says, and `rewrite ... using exact(h)`
  stays P0300.
- **Disagreement as its own error** instead of an obligation. Simpler to
  explain, but inconsistent with `fn.contract.determined`, and it rejects
  calls that a known equality would justify.
- **Matching up to unfolding** (Lean's definitional unification). It would
  find more parameters, but it costs unfolding at every call, it is less
  predictable, and it would look through bodies that sealing (RFC 0063)
  hides outside their module.
- **Proof types carry their proposition** in type identity. Whether two
  propositions are the same is the kernel's question (`types.logical`), so
  comparing them in the type checker would duplicate the kernel's job.
- **Use the expected type as well.** It finds more, but makes a call's
  meaning depend on its position, which `fn.contract.determined` also
  refuses ("not from an expected type").

## Prior art

- **Lean 4:** implicit arguments (`{a b : α}`) are solved by unification
  while the arguments are elaborated, including from the types of proof
  arguments: `Eq.symm h` finds `a` and `b` from `h : a = b`. Lean's
  unifier works up to definitional equality, and this RFC deliberately
  stops at the written form.
- **Coq:** implicit arguments are also solved by unification. Coq has the
  same up-to-conversion behavior, and its `Arguments` command controls
  which arguments are implicit.
- **Agda:** implicit arguments are solved by first-order pattern
  unification, with a "yellow" unsolved-meta error when nothing determines
  them. That error is the analogue of P0281.

## Unresolved questions

The decisions are listed in `issues/proof-argument-inference.md`:

- **Q1:** match only as written (recommended) or up to unfolding.
- **Q2:** decided: the type checker matches, on the written propositions.
- **Q3:** whether the same inference may also omit a logic fn's ordinary
  value parameters, so that `T::symm(h)` could stand for
  `T::symm(a, b, h)`. The recommendation is to leave that out of this RFC.
- **Q4:** decided: a disagreement is an obligation discharged as a hole,
  as `fn.contract.determined`.

Implementation sequence:

1. Lean model of type checking: stated propositions, the matching, and
   found arguments. Litmus programs and mutants for the three planted
   mistakes.
2. Rust type checker: the same.
3. Elaboration: use the found arguments, remove its call matching, emit
   agreement holes, and report P0281, with its page and a rendered-text
   test.
4. Verification: the litmus above, `cargo xtask check`,
   `cargo test --workspace`, `cargo xtask lean-compare types` and the Lean
   suite. Record the litmus marks in the build PR.
