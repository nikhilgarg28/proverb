# RFC 0046: `unfold!` names a body, not an equation

- **Status:** draft
- **Issue:** issues/unfold-term.md
- **Supersedes:** none
- **Depends on:** RFC 0008 (explicit logical unfolding, proposed, built),
  RFC 0041 (range loops and restated contracts, accepted)

## Summary

The owner decided on 2026-12-10 that `unfold!(f(args))` is a logical
term: one instantiated layer of `f`'s body at `args`, of `f`'s result
type. Today it is a proof of `f(args) === body`. RFC 0008's access rules
do not change: `unfold!` may be written only where RFC 0008 allows the
opening.

Three uses follow from that one meaning:

- **The equation.** `f(args) === unfold!(f(args))` holds by reflexivity.
  A goal of that form is proved with nothing more than `_`, so
  `prove!(f(a) === unfold!(f(a)))` gives the equation where it is needed.
- **Opening and folding a fact.** A proof of `@(f(a))` is accepted where
  `@(unfold!(f(a)))` is expected, and the reverse. Elaboration inserts
  the rewrite, so `prove!(unfold!(p(n)))` proves `@(p(n))`.
- **Signatures.** An `unfold!` in a signature (`needs`, `gives`, a
  logic fn's result) is expanded once, where the signature is declared.
  Callers see the body text, not the call. std's `Range` impls then write
  `gives(@(unfold!(Self::step(self, item, final!(self)))))`, not the
  body copied out (RFC 0041's restated contracts, now without
  duplication).

No new trust follows. Elaboration replaces every `unfold!` by the body
before the kernel sees the program. The kernel already converts by
unfolding definitions, so it needs no opacity tracking. Opacity is a
source rule: a body is seen only where `unfold!` is written.

Accepting this authorizes the revised rules `logic.unfold.application`,
`logic.unfold.scope` and `logic.unfold.privacy`, the new rules
`logic.unfold.open` and `logic.unfold.signature`, the examples in
`litmus/unfold-term/`, and the migration of RFC 0008's examples in
`litmus-packages/logical-unfolding/` listed under Rules. Nothing here has
run; the examples are paper examples. The build is in the elaboration
stage, with a small typer change (the type of `unfold!`).

## Motivation

RFC 0041 lets an implementation restate its members' contracts with its
own logic members written out. A call that selects that implementation
then sees, for `Range<u32>::next`, the full condition rather than
`Self::step(self, item, final!(self))`, which no caller outside std may
open. The price is duplication: std's twelve `Range` impls each write
out `step` and `within` twice, once as the logic fn's body and again in
`next`, `within_start` and `within_step`, and the restate check compares
the copies.

```
impl Iterator for Range<u32> {
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop {
        o.start <= n.start && n.end === o.end
    }
    logic fn within_start(o: ModelOf<Self>) -> @(o.start <= o.start && o.end === o.end) { _ }
    // ... within_step, next: the same bodies again
}
```

Today `unfold!(f(a))` is a proof of `f(a) === body`, so it can't stand in
for the body inside a proposition. It can only be passed to `rewrite`,
`trans` or `sym`. The same tension shows up in std's integer impls, which
carry 258 lemmas of the form

```
pub logic fn add_ok_eq(a: Int, b: Int)
    -> @(Self::add_ok(a, b) === (0 - pow2(127) <= a + b && a + b < pow2(127)))
{ unfold!(Self::add_ok(a, b)) }
```

each repeating its body, and 253 `let ok = unfold!(..);` lines
that put an equation in scope for the search. RFC 0008's own examples
prove `@(p(n))` with `rewrite p(n) => (n === n) using unfold!(p(n)); _`,
spelling the body out again, where `prove!(unfold!(p(n)))` would do.

Reading `unfold!(f(a))` as the body itself removes every copy:

```
logic fn within_start(o: ModelOf<Self>) -> @(unfold!(Self::within(o, o))) { _ }
pub logic fn add_ok_eq(a: Int, b: Int) -> @(Self::add_ok(a, b) === unfold!(Self::add_ok(a, b))) { _ }
logic fn law(n: Nat) -> @(p(n)) { prove!(unfold!(p(n))) }
```

## Design

### The term

`unfold!(f(args))` is a logical expression. Its type is `f`'s result
type at `args`, and its value is `f`'s body with `args` substituted: one
layer, so calls inside the body stay calls. Everything RFC 0008 says
about the callee still holds:

- which callee may be opened, and from where (`logic.unfold.context` to
  `logic.unfold.generic`);
- that `args` are checked like any call's, including the callee's
  `needs`;
- that only a checked pure logical definition may be opened
  (`logic.unfold.checked`).

It can be written wherever a logical expression of that type can: in
`@(..)`, in a logic fn's body, in a contract, under `prove!`. It is not
a run-time expression.

When the result type is `Prop`, `unfold!(p(a))` is a proposition, not a
proof of it. `@(unfold!(p(a)))` is the type of its proofs:

```
logic fn p() -> Prop { False }
logic fn lie() -> @(p()) { unfold!(p()) }     // error[P0200]: a `Prop`, where a proof is expected
```

### The equation

```
logic fn next(n: Nat) -> Nat { n + 1 }
logic fn law(n: Nat) -> @(next(n) === unfold!(next(n))) { _ }   // @(next(n) === n + 1)
```

The proof search proves a goal `e === unfold!(e)`, or
`unfold!(e) === e`, by reflexivity: the written `unfold!` is what lets it
see through `e`. The kernel checks that reflexivity by unfolding the
definition, which it already does. No other goal gets a body opened. A
goal `next(n) === n + 1` with no `unfold!` written stays unproved, as
today (`logic.unfold.scope`).

This replaces today's proof result. Old uses migrate as follows:

| Today | With this RFC |
|---|---|
| `let e = unfold!(f(a));` | `let e = prove!(f(a) === unfold!(f(a)));` |
| `rewrite f(a) => b using unfold!(f(a));` | `rewrite f(a) => unfold!(f(a));` (the hole is the equation) |
| `sym(unfold!(f(a)))`, `trans(unfold!(f(a)), h)` | `sym(prove!(f(a) === unfold!(f(a))))`, or state the goal and use `_` |
| `-> @(f(a) === body) { unfold!(f(a)) }` | `-> @(f(a) === unfold!(f(a))) { _ }` |

### Opening and folding a fact

A proof whose type is `P` is accepted where `Q` is expected when `Q`
can be obtained from `P` by replacing applications `f(a)` with
`unfold!(f(a))`, or the reverse, and each `unfold!` involved is written
in the source of `P` or of `Q`. Elaboration inserts the rewrite along
the reflexive equation. The proof term is explicit, and the kernel
checks it.

```
logic fn p(n: Nat) -> Prop { n === n }
logic fn law(n: Nat) -> @(p(n)) { prove!(unfold!(p(n))) }        // folds
fn use_it(n: u32, h: @(p(n))) -> u32 {
    let k: @(unfold!(p(n))) = h;                                    // opens: k proves n === n
    n
}
```

Where an `unfold!` is written, the source shows that a body is opened.
A fact that comes from a call is opened only when the expected type says
`unfold!`. The search never opens or folds on its own: a goal `@(p(n))`
with a fact `@(n === n)` in scope stays unproved without `unfold!`.

### Signatures

An `unfold!` in a declaration's signature is expanded once, in the
declaration's own context, where RFC 0008 checks the access. The
expanded signature is the one everyone else sees: callers, the restate
check of RFC 0041, and other packages. A caller who could not write
`unfold!(f(a))` still sees `f`'s body here, because the declaration
chose to export it. This is the same choice `add_ok_eq` makes today by
copying the body out.

```
impl Iterator for Range<u32> {
    logic fn step(b: ModelOf<Self>, item: ModelOf<Option<u32>>, a: ModelOf<Self>) -> Prop {
        if b.start < b.end { item === Some(b.start) && a.start === b.start + 1 && a.end === b.end }
        else { item === None && a === b }
    }
    fn next(&mut self) -> (item: Option<u32>)
        needs(&())
        gives(@(unfold!(Self::step(self, item, final!(self)))))
    { .. }
}
```

Here `next`'s declared `gives` is `step`'s body at `(self, item,
final!(self))`. Under `gen.trait.contract.restate` that is what a call
selecting `Range<u32>` sees, and it equals the trait's
`@(Self::step(self, item, final!(self)))` once opened, as the restate
check requires.

Three limits apply.

1. **Visibility.** The expanded signature must satisfy ordinary
   visibility, like any exported lemma (`logic.unfold.privacy`). A body
   that names a private field or a private helper can't be exported
   this way. The error is at the `unfold!`.
2. **No cycles.** A signature may not open its own declaration, directly
   or through the bodies it opens. Those bodies must be checked before
   the signature can be expanded.
3. **One layer.** Calls inside the expanded body stay calls, opaque to
   the caller unless the declaration opens them too with a nested
   `unfold!` of its own.

### What does not change

- RFC 0008's access rules, its diagnostics and its body dependencies:
  a signature that expands a body depends on that body.
- The search, apart from the reflexive equation above. It still never
  opens a body that no `unfold!` names.
- The kernel: no new judgement, no opacity flags.
- Run time: `unfold!` erases with all logic.

## Rules

`logic.unfold.open` and `logic.unfold.signature` are new;
`logic.unfold.application`, `logic.unfold.scope` and
`logic.unfold.privacy` are revisions of RFC 0008's proposed rules.

| Rule | Examples |
|---|---|
| `logic.unfold.application` | `litmus/unfold-term/body-term.accept.prvb`, `litmus/unfold-term/prop-is-not-proof.reject.prvb`, `litmus-packages/logical-unfolding/equation-value.accept.json`, `litmus-packages/logical-unfolding/equation-not-truth.reject.json`, `litmus-packages/logical-unfolding/equation-inline-rewrite.accept.json`, `litmus-packages/logical-unfolding/equation-prop-rewrite.accept.json`, `litmus-packages/logical-unfolding/call-obligation.reject.json`, `litmus-packages/logical-unfolding/different-application.reject.json`, `litmus-packages/logical-unfolding/explicit-free-helper.accept.json`, `litmus-packages/logical-unfolding/inherent-to-trait.accept.json`, `litmus-packages/logical-unfolding/nested-explicit.accept.json`, `litmus-packages/logical-unfolding/nested-one-layer.reject.json`, `litmus-packages/logical-unfolding/new-capture.reject.json`, `litmus-packages/logical-unfolding/no-implicit-opening.reject.json`, `litmus-packages/logical-unfolding/same-constructor-distinct-applications.reject.json`, `litmus-packages/logical-unfolding/wrapper-keeps-default-opaque.reject.json` |
| `logic.unfold.scope` | `litmus/unfold-term/equation-by-hole.accept.prvb`, `litmus/unfold-term/no-equation-without-unfold.reject.prvb`, `litmus-packages/logical-unfolding/equation-value.accept.json`, `litmus-packages/logical-unfolding/equation-no-effect.reject.json`, `litmus-packages/logical-unfolding/equation-leaves-block.accept.json`, `litmus-packages/logical-unfolding/equation-fold.accept.json`, `litmus-packages/logical-unfolding/equation-substitution.accept.json`, `litmus-packages/logical-unfolding/equation-compose.accept.json`, `litmus-packages/logical-unfolding/opening-does-not-escape.reject.json`, `litmus-packages/logical-unfolding/proof-leaves-block.accept.json` |
| `logic.unfold.open` | `litmus/unfold-term/fold-fact.accept.prvb`, `litmus/unfold-term/open-fact.accept.prvb`, `litmus/unfold-term/no-silent-open.reject.prvb`, `litmus/unfold-term/open-wrong-application.reject.prvb` |
| `logic.unfold.signature` | `litmus/unfold-term/signature-lemma.accept.prvb`, `litmus/unfold-term/signature-restated.accept.prvb`, `litmus-packages/unfold-term/signature-self-cycle.reject.json`, `litmus/unfold-term/signature-one-layer.reject.prvb`, `litmus-packages/unfold-term/signature-caller-sees-body.accept.json`, `litmus-packages/unfold-term/signature-no-access.reject.json` |
| `logic.unfold.privacy` | `litmus-packages/unfold-term/signature-private-field.reject.json`, `litmus-packages/logical-unfolding/hidden-helper-equation.accept.json`, `litmus-packages/logical-unfolding/private-field-other-file.reject.json` |

The other examples in `litmus-packages/logical-unfolding/` are migrated
in this PR by one mechanical rule: every `unfold!(X)` used as a proof
becomes `prove!(X === unfold!(X))`. Their structure, verdicts, expected
errors and cited rules are unchanged; only `equation-not-truth.reject`
keeps its bare `unfold!(p())`, which is the point of that example.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The typer gives `unfold!(f(a))` `f`'s result type, where today it gives `@(f(a) === ?)`. It checks the access rules as before. In a signature it records the expansion's dependency |
| Contracts, logic and proofs | One new conversion: a proof of `P` meets an expected `Q` that differs only by written `unfold!`s (`logic.unfold.open`). The search gains reflexivity for `e === unfold!(e)`. Restated contracts (RFC 0041) may use `unfold!`, and the comparison happens after expansion |
| Ownership and permissions | None. `unfold!` takes no permission, and an `unfold!` of a call with `needs` checks them as a call does |
| Erasure and runtime behavior | None: logic erases. `unfold!` is rejected in run-time positions as today |
| Modules, compilation and caching | A signature with `unfold!` depends on the opened body (`logic.unfold.dependencies`). Changing that body re-checks the signature's dependents, like any signature change |
| C interoperability | None |
| Diagnostics | "a `Prop`, where a proof is expected" when a Prop-valued `unfold!` is used as a proof. The access diagnostics of `logic.unfold.diagnostic` now also fire at signature sites, and a privacy error names the private item the expansion would export |
| Trust model and Lean model | No new trust: elaboration expands before the kernel. The Lean type-checking model gives `unfold!` its new type and adds the expected-type conversion. The kernel is unchanged |

## Alternatives

- **Keep the proof result and add a second form for the body** (say
  `body!(f(a))`). That gives two spellings of one opening and two access
  checks to keep in step. The owner preferred one construct.
- **Keep restating bodies by hand (RFC 0041 as accepted).** That works,
  but every body is written two or three times and the restate check
  exists only to compare the copies.
- **Let the search open bodies where the access rule allows.** RFC 0008
  rejected implicit opening, so that a proof's dependence on a body is
  visible. This RFC keeps that: an `unfold!` is written wherever a body is
  used.
- **Opening only, no folding.** Then `law -> @(p(n))` would need
  `rewrite` again. Folding is the same rewrite run backwards, with the
  same visibility (U2).

## Prior art

- Lean's `unfold f` and `delta f` tactics rewrite a goal by a
  definition's equation. Its `show`/`change` accepts a goal that is
  definitionally equal. Lean makes the definition irreducible only by
  attribute, so opacity there is a tactic-level convention, as here.
- Dafny's `reveal f()` makes an `opaque` function's body available to
  the verifier for the rest of a scope. Ours names one application, has
  no scope effect, and can be used as a term.
- F*'s `norm_spec [delta_only [f]] (f a)` states the one-step unfolding
  equation of one function. The equation here is the same, obtained by
  reflexivity.

## Unresolved questions

Recorded in `issues/unfold-term.md`:

- **U1: spelling of the equation.** Recommended (a): no dedicated form;
  `prove!(f(a) === unfold!(f(a)))`, with `_` where the goal is already
  written. Alternative (b): a short form such as `unfold_eq!(f(a))`.
  Blocks the migration of std's 253 `let ok = unfold!(..)` lines.
- **U2: folding.** Recommended (a): both opening and folding, as above.
  Alternative (b): opening only. Blocks `prove!(unfold!(p(n)))` as a
  proof of `@(p(n))`, and `litmus/unfold-term/fold-fact.accept.prvb`.

Implementation sequence after acceptance:

1. Typer (agent 2): `unfold!` typed at the callee's result type, in
   Rust and the Lean model. Signature sites are allowed and checked in
   the declaration's context.
2. Elaboration (agent 3): replace `unfold!` by the instantiated body.
   Search reflexivity for `e === unfold!(e)`. The expected-type
   conversion of `logic.unfold.open`. Signatures expanded at
   declaration.
3. std (agent 5): migrate the `unfold!` uses, replace the `*_ok_eq`
   bodies, and rewrite the `Range` impls with `unfold!` in place of the
   copied bodies.
4. Run `litmus/unfold-term/` and the migrated RFC 0008 package examples
   once their runners exist; until then they are design fixtures.
