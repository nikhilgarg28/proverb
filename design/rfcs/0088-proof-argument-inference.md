# RFC 0088: Logic-call parameters found from proof arguments

- **Status:** draft
- **Issue:** issues/proof-argument-inference.md
- **Supersedes:** none

## Summary

A call of a logic fn may leave out its type parameters and its logical
parameters. The compiler finds them from the arguments: from their types, as
for any generic call, and from each proof argument's proposition, which is
matched against the parameter's proposition as written. The matching is
first-order. The two propositions are compared constructor by constructor,
no definition is unfolded and no search runs.

```
pub logic fn exact<T: ExactEquiv, a: T, b: T>(h: @(a == b)) -> @(a === b) { .. }

logic fn f(x: Point, y: Point, h: @(x == y)) -> @(x === y) {
    exact(h)        // T = Point, a = x, b = y, read off h: @(x == y)
}
```

Elaboration already finds a left-out *logical* parameter this way, but no
rule states it. It also finds a *type* parameter fixed only by a proof, but
only after type checking has finished. At that point a bound on that type
(`T: ExactEquiv`) has no implementation selected, so the call fails with
P0300. This RFC:

1. states the inference as a rule (`logic.call.infer`), with its limits
   (`logic.call.infer.proposition`, `logic.call.infer.agree`);
2. moves the part that finds *types* into type checking, so a bound on a
   type found from a proof is resolved and diagnosed like any other bound
   (P0225 when unmet);
3. gives the two failures their own errors. A parameter nothing determines
   is P0281, and proofs that find one parameter as two different terms are
   P0282. Today both reach the kernel and are reported as P0312, a proof of
   the wrong proposition.

Accepting authorizes these rules and their build. The examples below were
run against the RFC 0084 build branch (`claude/rfc0084-build-members`):
`lemma-values-from-proofs` and `written-argument-wins` already check there.
`helper-type-from-proof` and `unmet-bound` fail with P0300, which this RFC
fixes. `disagreeing-proofs` and `written-form-only` are rejected with P0312
today and will be rejected with the new codes.

## Motivation

RFC 0084 adds `std::logical::exact(h)` so that a `rewrite` can turn a
`a == b` proof into the `a === b` it needs (`gen.std.exact-equiv.helper`):

```
logic fn use_it<T: Copy + ExactEquiv>(a: T, b: T, p: T -> Prop,
                                      h: @(a == b), pa: @(p(a))) -> @(p(b)) {
    rewrite a => b using exact(h);
    pa
}
```

Today this is P0300. `T` appears in `exact`'s signature only in its logical
parameters' types and in `h`'s proposition. The type checker treats every
proof type as the same type (`Kind::Proof`), so it learns nothing from `h`.
It leaves `T` open and selects no implementation of `ExactEquiv`, and
elaboration then finds `T = T` from the proposition with no witness to pass.
The workaround is `exact<T, a, b>(h)`, which names three things the proof
already says.

The same pattern recurs for any helper over a generic proposition: std's
lemma library (`std::logical::or_left(h)` and its kin), user lemmas that
take their values as logical generic parameters, and RFC 0084's own
`exact`.

## Design

### Where a proof argument's proposition comes from

An argument passed for a parameter of type `@(P)` has a proposition `Q`
known at the call when it is one of these:

- a local, parameter or field declared with type `@(Q)`;
- a fact name bound by a condition (`if h: c`, a `match` arm's name, a
  loop's `gives`), whose proposition is the condition;
- a call of a logic fn whose result is `@(R)`, with `Q` being `R` at that
  call's arguments;
- `prove!(Q)`, or a block whose last expression is one of these.

A `_` argument has no proposition of its own. It is the proof that search
finds for the parameter's proposition once the parameters are known, as
today (`elab.hole`). It contributes nothing to inference.

### Matching

For each proof argument with a known `Q`, in order, the compiler matches
`P` (the parameter's proposition, the callee's parameters still unknown)
against `Q`. A left-out parameter `v` met in `P` is found as the subterm of
`Q` at the same position. Matching walks the two written terms in step:

- An operator, a call of the same logic fn, a constructor, a field access, a
  literal or a quantifier matches one of the same kind and name, argument by
  argument.
- A parameter already found must meet a term equal to what it was found as.
  Equality here is the written term, compared after names are resolved.
- Anything else ends the match at that position without finding anything.
  That includes a definition that would need unfolding, a different
  operator, or a `rewrite` in force.

A type parameter is found from the types of what matched. When `a: T` is
found as `x` and `x: Point`, then `T = Point`, by the type checker's
ordinary unification. A logical parameter is found as the term itself, by
elaboration, which already does this (`first_order_match` in
`crates/elab/src/from_typed/logic.rs`).

Written arguments come first. A parameter given in `exact<Nat, x, y>(h)` is
not found again: it is substituted into `P` before matching, and a
disagreement then is the ordinary mismatch of `h` against its parameter
(P0312, as today).

### What the type checker does

The type checker already unifies each argument's type with its parameter's.
For a proof parameter it now also walks `P` and `Q` as above, using only
their types. At each position where `P` has a logical parameter `v: V` and
`Q` has a subterm `t: U`, it unifies `V` with `U`. It doesn't need the
terms' values, so the proposition still stays outside type identity
(`types.logical`), and two proof types still agree with each other. Once
the type parameters are found, the call's bounds are resolved as for any
generic call. An unmet bound is P0225, and a type parameter still open is
the existing "cannot infer" path.

### What elaboration does

Elaboration keeps its matching for logical parameters, against the
lowered propositions, and adds two diagnostics:

- **P0281:** a left-out logical parameter that no argument determines, in
  a logic body (in a runtime body it stays a hole for search, as today).
  The message names the parameter and the proof arguments whose
  propositions did not mention it at a matching position.
- **P0282:** a parameter found as two different terms (`logic.call.infer.agree`).
  The message names the parameter, the two terms, and the arguments they
  came from.

### Examples

```
logic fn chain<a: Int, b: Int, c: Int>(h1: @(a < b), h2: @(b < c)) -> @(a < c) { _ }

logic fn ok(x: Int, y: Int, z: Int, p: @(x < y), q: @(y < z)) -> @(x < z) {
    chain(p, q)                      // a = x, b = y, c = z
}
logic fn clash(w: Int, x: Int, y: Int, z: Int, p: @(w < x), q: @(y < z)) -> @(w < z) {
    chain(p, q)                      // P0282: `b` is `x` from p and `y` from q
}

logic fn pos(n: Int) -> Prop { 0 < n }
logic fn widen<a: Int>(h: @(0 < a)) -> @(0 <= a) { _ }
logic fn hidden(x: Int, p: @(pos(x))) -> @(0 <= x) {
    widen(p)                         // P0281: `pos(x)` is not `0 < _` as written
}
```

The fix for `hidden` is `widen<x>(p)`, or a `rewrite` to the unfolding
before the call.

## Rules

| Rule | Examples |
|---|---|
| `logic.call.infer` | `litmus/logic-call-infer/helper-type-from-proof.accept.prvb`, `litmus/logic-call-infer/lemma-values-from-proofs.accept.prvb`, `litmus/logic-call-infer/written-argument-wins.accept.prvb`, `litmus/logic-call-infer/unmet-bound.reject.prvb` |
| `logic.call.infer.proposition` | `litmus/logic-call-infer/written-form-only.reject.prvb` |
| `logic.call.infer.agree` | `litmus/logic-call-infer/disagreeing-proofs.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The type checker unifies the types of matched subterms of proof arguments' propositions. Proof types still carry no proposition in type identity. Bounds on types found this way resolve at type checking. |
| Contracts, logic and proofs | A logic call may omit type and logical generic arguments that its proof arguments determine. Nothing that checks today changes meaning. Matching never unfolds or searches, so which proposition a call proves is fixed by what is written. |
| Ownership and permissions | None. Permission steps' logical parameters are found the same way. |
| Erasure and runtime behavior | None: logical parameters and proofs are erased. |
| Modules, compilation and caching | None. The inference is local to the call. |
| C interoperability | None. |
| Diagnostics | New P0281 and P0282, each with a page and a rendered-text test. A call that fails today with P0300 or P0312 for these reasons gets the new code. |
| Trust model and Lean model | The kernel still checks the elaborated call, so a wrong inference can only cause a rejection, never an unsound acceptance. The Lean model of type checking gains the type-level walk, and its elaboration model already matches logical arguments. |

## Alternatives

- **Keep explicit arguments** (`exact<T, a, b>(h)`). This needs no change,
  but it repeats what the proof says, and `rewrite ... using exact(h)`
  stays P0300 rather than becoming a clear error.
- **Find types in elaboration** and select the implementation there. That
  would move impl selection out of the type checker, and the owner's
  standing rule keeps trait resolution in the type checker.
- **Matching up to unfolding** (Lean's definitional unification). It would
  find more parameters, but it costs unfolding at every call, it is less
  predictable, and it would make the inferred proposition depend on
  definitions' bodies, which sealing (RFC 0063) hides outside their module.
- **Proof types carry their proposition** in type identity. The proposition
  would then be compared by the type checker, but whether two propositions
  are the same is the kernel's question (`types.logical`). Comparing them
  here would duplicate the kernel's job and still need unfolding to be
  complete.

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
- **Q2:** new codes P0281/P0282 (recommended) or keep P0312.
- **Q3:** whether the same inference may also omit a logic fn's ordinary
  value parameters, so that `T::symm(h)` could stand for
  `T::symm(a, b, h)`. The recommendation is to leave that out of this RFC.

Implementation sequence:

1. Lean model of type checking: the walk that unifies matched subterms'
   types. Litmus programs and a mutant that drops it.
2. Rust type checker: the same walk at proof arguments of logic calls.
3. Elaboration: P0281/P0282 in place of P0312/P0300, with diagnostic pages
   and rendered-text tests.
4. Verification: the litmus above, `cargo xtask check`,
   `cargo test --workspace`, `cargo xtask lean-compare types` and the Lean
   suite.
