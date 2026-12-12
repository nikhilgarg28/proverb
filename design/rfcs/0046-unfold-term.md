# RFC 0046: `unfold!` names a body, not an equation

- **Status:** accepted
- **Issue:** issues/unfold-term.md
- **Supersedes:** none
- **Depends on:** RFC 0008 (explicit logical unfolding, proposed, built),
  RFC 0041 (range loops and restated contracts, accepted)

## Summary

Accepted by the owner on 2026-12-10, with U1 and U2 as recommended.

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
  `@(unfold!(f(a)))` is expected, and the reverse, by conversion, so
  `prove!(unfold!(p(n)))` proves `@(p(n))`.
- **Signatures.** An `unfold!` in a signature (`needs`, `gives`, a
  logic fn's result) is expanded once, where the signature is declared.
  Callers see the body text, not the call. std's `Range` impls then write
  `gives(@(unfold!(Self::step(self, item, final!(self)))))`, not the
  body copied out (RFC 0041's restated contracts, now without
  duplication).

No new trust follows. Elaboration replaces every `unfold!` by the body
before the kernel sees the program, and proves the equation it relies on
the way it does today: in the chapter 13 core that proof is reflexivity,
which the kernel checks by unfolding the definition once (elab's
`unfold` lowering on the new pipeline). The old pipeline's proof kernel
seals bodies and proves the equation with an opaque `$unfold equation`
constant; there the same rewrite runs along that constant, which is the
path RFC 0008 already uses. Opacity is a source rule: a body is seen only
where `unfold!` is written.

Accepting this authorizes the revised rules `logic.unfold.application`,
`logic.unfold.scope`, `logic.unfold.privacy` and
`logic.unfold.dependencies`, a note in `gen.trait.contract.restate`, the
new rules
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
carry 258 lemmas of the form (counted on std Build branch nr89n9 at
85193059, over `std/**/*.prvb` without the generated loose-layout copy
`std/prim.prvb`)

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

An `unfold!(h(..))` inside a logic fn `g`'s body is part of that body:
a later `unfold!(g(..))` shows `h`'s body there, and opening `g` depends
on `h`'s body too. A body may not open its own fn, directly or through
the bodies it opens.

It can be written wherever a logical expression of that type can: in
`@(..)`, in a logic fn's body, in a contract, under `prove!`. It is not
a run-time expression.

When the result type is `Prop`, `unfold!(p(a))` is a proposition, not a
proof of it. `@(unfold!(p(a)))` is the type of its proofs:

```
logic fn p() -> Prop { False }
logic fn lie() -> @(p()) { unfold!(p()) }     // error: type does not match
```

### The equation

```
logic fn next(n: Nat) -> Nat { n + 1 }
logic fn law(n: Nat) -> @(next(n) === unfold!(next(n))) { _ }   // @(next(n) === n + 1)
```

Two terms are *equal up to written unfolding* when they are equal after
each `unfold!(e)` written in them is replaced by `e`. The proof search
proves a goal `a === b` whose sides are equal up to written unfolding:
the written `unfold!` is what lets it see through `e` (U1). The kernel checks that reflexivity by unfolding the
definition, which it already does. No other goal gets a body opened. A
goal `next(n) === n + 1` with no `unfold!` written stays unproved, as
today (`logic.unfold.scope`).

This replaces today's proof result. Old uses migrate as follows:

| Today | With this RFC |
|---|---|
| `let e = unfold!(f(a));` | `let e = prove!(f(a) === unfold!(f(a)));` |
| `rewrite f(a) => b using unfold!(f(a));` | `rewrite f(a) => unfold!(f(a));` (the hole is the equation; `logic.rewrite.limits`' "`t` may not occur in `u`" applies to `u` after expansion) |
| `sym(unfold!(f(a)))`, `trans(unfold!(f(a)), h)` | `sym(prove!(f(a) === unfold!(f(a))))`, or state the goal and use `_` |
| `-> @(f(a) === body) { unfold!(f(a)) }` | `-> @(f(a) === unfold!(f(a))) { _ }` |

### Opening and folding a fact

A proof whose type is `P` is accepted where `Q` is expected when `P` and
`Q` are equal up to written unfolding (opening one way, folding the
other, U2). Only an `unfold!` written in the current declaration's own
source counts: in its body, or in its own signature while its body is
checked. An expanded signature of another declaration carries no
`unfold!`, so routing a proof through a callee opens nothing for the
caller (`open-through-callee.reject`). In the chapter 13 core the
two types are definitionally equal, so the kernel accepts the proof by
conversion. On the old pipeline, which seals bodies, elaboration inserts a
rewrite along the sealed equation. Either way the access rule is
enforced before the kernel, by type checking and elaboration.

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

An `unfold!` may be written in a declaration's signature: parameter
types (proof parameters included), `needs`, `gives`, a logic fn's
result, and a restated member signature. It is expanded once, in the
declaration's own context, where RFC 0008 checks the access; the opened
call's own obligations are discharged there, with the declaration's
earlier parameters and `needs` in scope. A trait's member signatures
have no implementation context (`logic.unfold.defaults`), so they can't
open an implementation's member. The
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
2. **No cycles.** Declarations are checked in an order where each
   signature follows the bodies it opens, and each body follows the
   signatures of what it uses. A cycle is an error: a signature opening
   `p` whose body calls that signature's declaration is rejected
   (`signature-self-cycle.reject`).
3. **One layer.** Calls inside the expanded body stay calls, opaque to
   the caller unless the declaration opens them too with a nested
   `unfold!` of its own.

### What does not change

- RFC 0008's access rules and diagnostics.
- Body dependencies, with one addition: a signature that writes
  `unfold!` is its expansion, so the declaration depends on each opened
  body, its interface fingerprint is that of the expansion, and editing
  an opened body changes that signature for every user, in other packages
  too. That is the declaration's choice to export the body, like writing
  the body out today.
- The search, apart from the reflexive equation above. It still never
  opens a body that no `unfold!` names.
- The kernel: no new judgement.
- Run time: `unfold!` erases with all logic.

## Rules

`logic.unfold.open` and `logic.unfold.signature` are new;
`logic.unfold.application`, `logic.unfold.scope`, `logic.unfold.privacy`
and `logic.unfold.dependencies` are revisions of RFC 0008's proposed
rules; `gen.trait.contract.restate` (accepted, RFC 0041) gains a note
that a restated signature may write `unfold!`. `logic.unfold.dependencies`
has no example of a changed body behind a signature: a package example
has one version of each file, so the change itself is not expressible
here. The examples that depend on U1 or U2 (`equation-by-hole`,
`fold-fact`, `open-fact`) use the recommended options.

| Rule | Examples |
|---|---|
| `logic.unfold.application` | `litmus/unfold-term/body-term.accept.prvb`, `litmus/unfold-term/body-unfold.accept.prvb`, `litmus-packages/unfold-term/body-self-open.reject.json`, `litmus-packages/logical-unfolding/equation-value.accept.json`, `litmus-packages/logical-unfolding/equation-not-truth.reject.json`, `litmus-packages/logical-unfolding/equation-inline-rewrite.accept.json`, `litmus-packages/logical-unfolding/equation-prop-rewrite.accept.json`, `litmus-packages/logical-unfolding/call-obligation.reject.json`, `litmus-packages/logical-unfolding/different-application.reject.json`, `litmus-packages/logical-unfolding/explicit-free-helper.accept.json`, `litmus-packages/logical-unfolding/inherent-to-trait.accept.json`, `litmus-packages/logical-unfolding/nested-explicit.accept.json`, `litmus-packages/logical-unfolding/nested-one-layer.reject.json`, `litmus-packages/logical-unfolding/new-capture.reject.json`, `litmus-packages/logical-unfolding/no-implicit-opening.reject.json`, `litmus-packages/logical-unfolding/same-constructor-distinct-applications.reject.json`, `litmus-packages/logical-unfolding/wrapper-keeps-default-opaque.reject.json` |
| `logic.unfold.scope` | `litmus/unfold-term/equation-by-hole.accept.prvb`, `litmus/unfold-term/no-equation-without-unfold.reject.prvb`, `litmus-packages/logical-unfolding/equation-value.accept.json`, `litmus-packages/logical-unfolding/equation-opens-application.accept.json`, `litmus-packages/logical-unfolding/equation-leaves-block.accept.json`, `litmus-packages/logical-unfolding/equation-fold.accept.json`, `litmus-packages/logical-unfolding/equation-substitution.accept.json`, `litmus-packages/logical-unfolding/equation-compose.accept.json`, `litmus-packages/logical-unfolding/equation-inline-rewrite.accept.json`, `litmus-packages/logical-unfolding/opening-does-not-escape.reject.json`, `litmus-packages/logical-unfolding/proof-leaves-block.accept.json` |
| `logic.unfold.open` | `litmus/unfold-term/fold-fact.accept.prvb`, `litmus/unfold-term/open-fact.accept.prvb`, `litmus/unfold-term/no-silent-open.reject.prvb`, `litmus/unfold-term/open-wrong-application.reject.prvb`, `litmus/unfold-term/open-through-callee.reject.prvb`, `litmus-packages/unfold-term/open-no-access.reject.json` |
| `logic.unfold.signature` | `litmus/unfold-term/signature-lemma.accept.prvb`, `litmus/unfold-term/signature-restated.accept.prvb`, `litmus/unfold-term/signature-one-layer.reject.prvb`, `litmus/unfold-term/restate-wrong-application.reject.prvb`, `litmus/unfold-term/open-through-callee.reject.prvb`, `litmus-packages/unfold-term/signature-caller-sees-body.accept.json`, `litmus-packages/unfold-term/signature-no-access.reject.json`, `litmus-packages/unfold-term/signature-self-cycle.reject.json`, `litmus-packages/unfold-term/trait-signature-unfold.reject.json` |
| `logic.unfold.privacy` | `litmus-packages/unfold-term/signature-private-field.reject.json`, `litmus-packages/unfold-term/signature-caller-sees-body.accept.json`, `litmus-packages/logical-unfolding/hidden-helper-equation.accept.json`, `litmus-packages/logical-unfolding/private-field-other-file.reject.json` |
| `logic.unfold.dependencies` | `litmus-packages/unfold-term/signature-caller-sees-body.accept.json`, `litmus-packages/logical-unfolding/changed-opened-body.reject.json`, `litmus-packages/logical-unfolding/checked-definition.accept.json` |
| `gen.trait.contract.restate` | `litmus/unfold-term/signature-restated.accept.prvb`, `litmus/unfold-term/restate-wrong-application.reject.prvb`, `litmus/range-loops/restated-concrete.accept.prvb`, `litmus/range-loops/not-restated.reject.prvb` |

The other examples in `litmus-packages/logical-unfolding/` are migrated
in this PR by one mechanical rule: every `unfold!(X)` used as a proof
becomes `prove!(X === unfold!(X))`. Their structure, verdicts, expected
errors and cited rules are unchanged, with four exceptions:

- `equation-not-truth.reject` keeps its bare `unfold!(p())`. That is its
  point, and its question is reworded.
- `equation-inline-rewrite.accept` becomes `rewrite next(n) =>
  unfold!(next(n)); _`, so it still tests the direct rewrite.
- `call-obligation.reject` and `runtime-body.reject` become
  `let t = unfold!(..);`. Otherwise the equation's left side, an ordinary
  call, would fail first and they would stop testing the opening.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The typer gives `unfold!(f(a))` `f`'s result type, where today it gives `@(f(a) === ?)`. It checks the access rules as before. In a signature it records the expansion's dependency |
| Contracts, logic and proofs | One new conversion: a proof of `P` meets an expected `Q` that differs only by written `unfold!`s (`logic.unfold.open`). The search gains reflexivity for `e === unfold!(e)`. Restated contracts (RFC 0041) may use `unfold!`, and the comparison happens after expansion |
| Ownership and permissions | None. `unfold!` takes no permission, and an `unfold!` of a call with `needs` checks them as a call does |
| Erasure and runtime behavior | None: logic erases. `unfold!` is rejected in run-time positions as today |
| Modules, compilation and caching | A signature with `unfold!` depends on the opened body (`logic.unfold.dependencies`). Changing that body re-checks the signature's dependents, like any signature change |
| C interoperability | None |
| Diagnostics | A Prop-valued `unfold!` used as a proof is an ordinary type mismatch. The access diagnostics of `logic.unfold.diagnostic` now also fire at signature sites, a privacy error names the private item the expansion would export, and a cycle is reported at the `unfold!` that closes it. `logic.unfold.open` is a conversion at an expected type, an exception to P0200's "types are never converted on their own" that its page should name |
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
3. std (agent 5): migrate the `unfold!` uses (the integer templates and
   `std/lifetime/lifetime.prvb`'s proof uses), replace the `*_ok_eq`
   bodies, and rewrite the `Range` impls with `unfold!` in place of the
   copied bodies. The elab tests that expect today's equation type move
   with step 2.
4. Run `litmus/unfold-term/` and the migrated RFC 0008 package examples
   once their runners exist; until then they are design fixtures.
