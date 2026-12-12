# RFC 0063: Which logic bodies proof search sees, `open logic fn`, and opaque propositions

- **Status:** proposed
- **Issue:** issues/logic-body-visibility.md
- **Supersedes:** none
- **Depends on:** RFC 0008 (explicit logical unfolding, proposed, built),
  RFC 0046 (`unfold!` names a body, accepted), RFC 0047 (linear
  arithmetic, proposed)

## Summary

The owner decided on 2026-12-12, in the thread on sealing logic fns
for proof search (D2 as revised at 08:36Z):

- **D1.** A logic fn's body is hidden from proof search everywhere if
  the fn is recursive. Only a written `unfold!` opens it.
- **D2.** A logic fn that is not `open` has its body hidden from proof
  search everywhere, its own module included. A rewrite to its
  unfolding, `rewrite E => unfold!(E);`, opens that one application `E`,
  one layer (revised 10:00Z and 18:40Z, below).
- **D3.** A binary qualifier, `open logic fn`, makes the body seen
  wherever the fn's name is visible. `pub` already says how far that is,
  so the qualifier takes no visibility level of its own.
- **D5** (18:40Z-18:43Z). `unfold!` stays a term (RFC 0046), so a
  signature can name an unfolding and a proof can bind one; there is no
  `unfold E;` statement. A closed fn, free or an implementation member,
  opens from its declaring module and the modules inside it: the
  module is the unit, and the earlier same-receiver condition on
  implementation members is dropped.
- **D4.** A `prop` declared with no body (`prop Dead(k: Lifetime);`) is
  an opaque proposition. Only trusted declarations produce its proofs.

This RFC states those decisions as rules. It revises the opacity rules
of RFC 0008 and RFC 0046 in two places. `logic.unfold.scope` says "a
goal is proved through a body only where `unfold!` names it": an
rewrite to `unfold!(E)` now counts as naming it, and an `open` fn's body
is seen without one. Nothing changes in the kernel: it stays transparent,
as decided on 2026-12-11 ("opaque only in proof search"). Only the
elaborator's comparisons are affected: the proof search that fills holes
(`logic.hole`) and, under S4, a proof passed where another proposition
is expected (`logic.unfold.open`).

Whether search sees a body is a property of the fn alone (`open` or
not), never of where the proof stands. There is no module boundary to
learn, and the search keeps one sealed set for the whole program.

The owner also decided (09:22Z) S3, S4 and S5 of the issue:

- **S3.** The body of a `pub open` fn, expanded, names only declarations
  at least as visible as the fn.
- **S4.** Open bodies and `rewrite E => unfold!(E);` also count where a proof is
  passed to an expected type (`h: @(small(i))` where `@(i < 10)` is
  wanted), not only in a hole.
- **S5.** A statement `unfold E;` opens one application. Reversed at
  18:40Z: the owner chose no separate statement. `unfold!` stays a term
  (RFC 0046), usable in signatures and bindable
  (`let e = prove!(E === unfold!(E));`), and opening one application for
  search is written with chapter 5's existing
  `rewrite E => unfold!(E);`. A diagnostic points at the rewrite when an
  unused unfolding equation is in scope.

A Codex review (2026-12-12 09:14Z) agreed with the design, voted yes on
S3 and S4, and asked for precision: the `open` privacy check runs on the
expanded body; opaque propositions are never converted to `True`, to
each other, or across arguments; diagnostics suggest local openings and
lemmas before `open`. Its second note (09:58Z) proposed dropping the
*stated openings* of the earlier draft (an in-scope equation
`E === unfold!(E)` opening `E` for search), and making a statement `unfold E;`
sugar for chapter 5's existing `rewrite E => unfold!(E);`. The owner
chose that at 10:00Z, then (18:40Z) kept the rewrite and dropped the
statement. So an equation has no effect on comparison again,
as RFC 0046 says, and the provenance questions the earlier draft had to
answer (a reversed equation, one from a lemma, a parameter, an inner
block) do not arise: only a rewrite changes comparison.

**What has run.** None of these rules is built. A scratch build of the
compiler (not committed) sealed bodies in search under several rules and
counted std's declarations that stop being covered on the chapter 13
path:

| Rule tried | std declarations that stop being covered |
|---|---|
| every logic fn sealed (the unmerged sealing branch, `claude/search-sealing-wip`) | 546 |
| every logic fn sealed, `std::logical` left open | 228 |
| only recursive fns sealed | 0 |
| sealed outside the declaring module (path prefix) | 546 |
| sealed outside the declaring module, `std::logical` left open | 0 |

The 546 come from `std::prim` contracts that reach into `std::logical`'s
vocabulary: the `+ - * / %` impls on `Int` and `Nat`, `widen`, `pow2`,
`shl` and `shr`. Under this RFC std marks those `open`. The remaining
228 are the 72 compound assignments (`add_assign` ..) and the impls that
use them: each proves `add_assign_ok(a, b) ==> add_ok(a, b)` through the
`Add` impl's `add_ok`. Their bodies state both equations
(`prove!(Self::add_assign_ok(self, rhs) === unfold!(..))` and the same
for `add_ok`); under this RFC std writes `rewrite Self::add_assign_ok(self,
rhs) => unfold!(Self::add_assign_ok(self,
rhs)); rewrite <i128 as Add<i128>>::add_ok(self, rhs) => unfold!(<i128 as Add<i128>>::add_ok(self, rhs));` instead, a
mechanical change to the templates. A scratch search step that moves the
goal and the facts along each equation, which is how the rewrite is
built, makes all 228 pass (`claude/search-sealing-wip` 808fc0846, not
merged; it still mis-types one transport through a proof written inside
a fact, in `std::logical::get`, to fix in the build). The merged
compiler (`claude/project-thread-q5jiel`) still sees every body.

## Motivation

A goal often needs to see through a small definition. std's integer
contracts are written with helpers:

```
impl Add<i128> for i128 {
    type Output = i128;
    logic fn add_ok(a: Int, b: Int) -> Prop { 0 - pow(2, 127) <= a + b && a + b < pow(2, 127) }
    fn add<A: Assurance>(self, rhs: i128) -> (r: i128)
        needs(&A::Token, bound: @(A::bound(Self::add_ok(self, rhs))))
        gives(@(Self::add_ok(self, rhs)), @(widen(r) === self + rhs))
    { .. }
}
```

The body must prove `Self::add_ok(self, rhs)` and `widen(r) === self +
rhs`. Neither can be proved while `add_ok`, `widen` and `+` on `Int` are
closed to search. Writing `unfold!` at each of the 546 places is noise:
these helpers are abbreviations, and their bodies are what the author
means.

Recursive fns are different. Seeing `len(l)`'s body once only rewrites
it into a `match` on `l` with another `len` call. Search would be
unfolding without end or guessing. `unfold!` already says which
application to open and how far, and that stays the only way for them.

A helper's body is part of what its author promises only if the author
says so. If every proof may lean on every body, a helper cannot change
its definition without breaking proofs it never sees. `open` is that
promise, made on the fn, so the reader of a fn learns from its
declaration alone whether proofs elsewhere may see through it. This is
stricter than Verus and Creusot, which close a body only outside its
module (see Prior art). Where a proof needs a body that is not `open` and `unfold!` is
allowed, the author writes `rewrite E => unfold!(E);` once, and search uses it.

A protocol sometimes needs a proposition nobody can prove by hand.
std's lifetimes:

```
// Only the permission step End introduces this proposition.
pub prop Dead(k: Lifetime);

trusted "End consumes the capability before the place is released"
fn end_shared<k: Lifetime, T: ?Discard>(place: &T)
    needs(alive: Alive(k)) gives(@Dead(k));
```

The grammar allows `prop name(..);` (`syntax.decl`), but no rule says
what it means.

## Design

### Which bodies search sees

```
// in module m (src/m.prvb):
pub logic fn hidden(n: Nat) -> Nat { n + 1 }
pub open logic fn shown(n: Nat) -> Nat { n + 1 }

logic fn a(n: Nat) -> @(hidden(n) === n + 1) { _ }      // rejected: not open, even here
logic fn b(n: Nat) -> @(hidden(n) === n + 1) {
    rewrite hidden(n) => unfold!(hidden(n));                                   // a rewrite
    _
}                                                       // accepted

// in the root module:
logic fn c(n: Nat) -> @(crate::m::shown(n) === n + 1) { _ }   // accepted: open

#[decreases(n)]
logic fn sum_to(n: Nat) -> Nat { if n === 0 { 0 } else { n + sum_to(n - 1) } }

logic fn d() -> @(sum_to(0) === 0) { _ }                   // rejected: recursive, not open
logic fn e() -> @(sum_to(0) === 0) {
    rewrite sum_to(0) => unfold!(sum_to(0));                                      // one layer
    _
}                                                          // accepted
```

Proof search *sees* a logic fn's body when the fn is `open`, its name is
visible there, and for a member its implementation can be selected
(`logic.search.bodies`). It sees no other body. A logic fn is
*recursive* when its body calls it, or it declares `#[decreases]`
(`logic.fn.recursive`); a recursive fn cannot be `open`.

Where search sees a body, it may replace any application of the fn by
one layer of its body, as `unfold!` would, until no application of a
seen body is left. That ends: `open` bodies are not recursive, and a
call of a trait member through a type parameter's evidence names the
trait's member, which stays closed (`logic.unfold.generic`), so no cycle
through dispatch is unfolded. Terms past the search's size limit fail
the hole with an error naming the limit, as `linear`'s caps do. Under
S4, a proof passed where another proposition is expected is compared
the same way. This covers every step of the hole search: a known fact,
`compute`, and `linear` (`logic.hole`). The proof that elaboration
writes is checked by the kernel as before. The kernel unfolds every
definition, so a seen body needs no new kernel step.

A rewrite to an unfolding, `rewrite E => unfold!(E);` with no `using`
(`logic.rewrite.unfold`), has its proof found by reflexivity, so it needs
what that `unfold!` needs (RFC 0008, RFC 0046). Chapter 5's rewrite
already does what is wanted: from the statement to the end of the
block, every comparison (facts in scope, later facts, the goal, a proof
passed where another proposition is expected) replaces `E` by its
unfolding (`logic.rewrite.compare`). `E` is one term matched up to
evaluation, not a pattern, so `f(b)` stays closed beside `rewrite f(a) => unfold!(f(a));`
unless `b` evaluates to `a`. Rewrites apply in the order written, so
unfolding goes outside in:

```
logic fn f() -> @(sum_to(2) === 3) {
    rewrite sum_to(2) => unfold!(sum_to(2));   // sum_to(2 - 1) is sum_to(1) before the next rewrite
    rewrite sum_to(1) => unfold!(sum_to(1));
    rewrite sum_to(0) => unfold!(sum_to(0));
    _
}
```

Written the other way round (`rewrite sum_to(0) => unfold!(sum_to(0));` first), `sum_to(0)` is
produced only by a later rewrite and stays closed. One change to
`logic.rewrite.compare` makes the outside-in order work: the result is
evaluated after each rewrite, not only after the last, so `sum_to(2 -
1)` is `sum_to(1)` when the next rewrite looks. This helps any sequence
of rewrites.

An equation `prove!(E === unfold!(E))` stays an ordinary equality and
opens nothing (`logic.eq.use`, `logic.unfold.scope`).

Elsewhere nothing changes from RFC 0046: an application is opened only
by a written `unfold!`, where the access rules allow one.

### `open logic fn`

```
function    = (`trusted` string)? (`open`? `logic` | `extern`)? `fn` name generics?
              ..
```

`open` is a name everywhere except directly before `logic`
(`syntax.lex.contextual`), so `open fn` is a syntax error. `open` is
part of the fn's signature (`logic.fn.open`):

- On a free logic fn with a body, and on a member with a body of an
  implementation that implements no trait, the author writes it or not.
- On a trait's logic member, the trait author decides it, and every
  implementation's member for it follows: it is `open` exactly when the
  trait's member is. Writing `open` where the trait does not, or leaving
  it off where the trait has it, is an error (P0258), like any other
  difference from the trait's signature. The owner chose this on
  2026-12-12 (08:58Z): `open` changes what other code may rely on, so it
  is a qualifier and part of the signature, and a trait author can use it
  to make every implementation ergonomic to prove against.

```
pub trait Store {
    open logic fn spec(&self) -> Nat;
    fn get(&self) -> (r: u32) gives(@(widen(r) === self.spec()));
}
impl Store for Cell {
    open logic fn spec(&self) -> Nat { widen(self.v) }   // must be open
    fn get(&self) -> (r: u32) gives(..) { self.v }         // proved by seeing spec
}
fn use_cell(c: &Cell) { .. c.spec() .. }                   // sees Cell's spec
fn use_any<S: Store>(s: &S) { .. s.spec() .. }             // closed: no single body
```

Through a type parameter's evidence no implementation is selected, so a
trait's `open` member stays closed in generic code.

An `open` trait member costs every implementation: each must give a
non-recursive body that satisfies S3, so an implementation over a
private recursive representation needs a public helper to state it.
Intended use: `open` trait members for definitions whose implementations
are meant to expose them; closed members with laws for abstract
interfaces, representations and invariants. std marks a trait member
`open` only with a reason, since changing it later changes every
implementation. Generic code relies
on the trait's contracts, which state the relations every
implementation proves. An `open` trait member with a default body gives
that body to each implementation that inherits it, seen where that
implementation is selected (revised `logic.unfold.defaults`; an
inherited default is otherwise never opened).

`open` is an error (P0255) on a recursive fn, on a permission step, on
a free or implementation declaration without a body, and on a trait
member whose default body is recursive. An implementation's member for
an `open` trait member must have a body and must not be recursive
(P0255).

An `open` fn's body is seen by search, and may be opened by `unfold!`,
wherever its name is visible and its implementation, for a member, can
be selected (`logic.unfold.generic`). Since its body is now part of what
other modules rely on, under S3 the body must name only declarations
whose effective visibility reaches as far as the fn's, as a signature
must (P0257, `logic.fn.open.privacy`). On a private fn `open` is
allowed. Removing `open`, or changing an `open` fn's body, is a breaking
change for its users, like removing `pub`.

Why a qualifier and not an attribute: a qualifier changes what other
code may rely on (`pub`, `unsafe`, `extern`); an attribute tells the
compiler how to treat the item without changing what it promises
(`#[decreases]`, `#[test]`). Taking `open` off can break proofs in other
modules.

### Opaque propositions

```
prop Done(n: Nat);

fn after(n: u32, d: @Done(n)) -> u32 { n }
fn again(n: u32, d: @Done(n)) -> u32 { after(n, d) }           // accepted

logic fn bad(n: Nat, d: @Done(n)) -> @(false) { match d {} }   // rejected: P0256
logic fn forge(n: Nat) -> @Done(n) { _ }                       // rejected: P0312
logic fn peek(n: Nat) -> @Done(n) { prove!(unfold!(Done(n))) } // rejected: P0250
```

A `prop` declared with `;` in place of arms is *opaque*
(`logic.prop.opaque`). It has no arms: it cannot be built with
`Name::Arm @ ..`, a `match` on its proof is an error (P0256), and
`unfold!` of it is an error (P0250). Its proofs come only from the trust
base (`trust.base`): std's trusted rules, such as `end_shared`, an
imported trusted C declaration, or under RFC 0011 an `assume!` in a
trusted body. Code also receives them as parameters and facts. Search
never sees through it. `prop P {}`, with braces and no arms, stays what
it is today: a proposition with no proofs.

In the core it is a definition of type `Π params. Prop` whose value is
`True`, marked opaque, so neither the kernel nor search unfolds it. The
value is there only to show that assuming the proposition can never
prove `False`. Both kernels already admit opaque definitions this way:
Lean's model has `opaqueBody`, and the Rust proof kernel's `Definition`
has an `opaque` flag. Nothing is added to them.

## Rules

Proposed rules are in `spec/63-proposed-search-visible-bodies.md`.

| Rule | Examples |
|---|---|
| `logic.fn.recursive` | `litmus/search-visible/recursive-sealed-at-home.reject.prvb`, `litmus-packages/search-visible/recursive-by-unfold.accept.json`, `litmus-packages/search-visible/calls-recursive.accept.json` |
| `logic.search.bodies` | `litmus/search-visible/module-helper-sealed.reject.prvb`, `litmus-packages/search-visible/other-module-sealed.reject.json`, `litmus/search-visible/impl-member-from-free-fn.reject.prvb`, `litmus-packages/search-visible/open-other-module.accept.json` |
| `logic.rewrite.unfold` | `litmus-packages/search-visible/unfold-statement.accept.json`, `litmus-packages/search-visible/unfold-explicit-proof.accept.json`, `litmus/search-visible/unfold-equation-no-effect.reject.prvb`, `litmus-packages/search-visible/unfold-one-application.reject.json`, `litmus-packages/search-visible/unfold-block-scope.reject.json`, `litmus-packages/search-visible/unfold-equal-args.reject.json`, `litmus-packages/search-visible/unfold-let-alias.accept.json`, `litmus-packages/search-visible/unfold-each-layer.accept.json`, `litmus-packages/search-visible/unfold-order.reject.json`, `litmus-packages/search-visible/unfold-repeated.reject.json`, `litmus-packages/search-visible/linear-unfold.accept.json`, `litmus-packages/search-visible/calls-recursive.accept.json`, `litmus-packages/search-visible/recursive-by-unfold.accept.json` |
| `logic.fn.open` | `litmus-packages/search-visible/open-other-module.accept.json`, `litmus-packages/search-visible/open-member-other-module.accept.json`, `litmus-packages/search-visible/open-other-package.accept.json`, `litmus-packages/search-visible/open-recursive.reject.json`, `litmus-packages/search-visible/open-no-body.reject.json`, `litmus-packages/search-visible/open-trait-member.accept.json`, `litmus-packages/search-visible/open-impl-not-in-trait.reject.json`, `litmus-packages/search-visible/open-impl-missing.reject.json`, `litmus-packages/search-visible/open-trait-generic.reject.json`, `litmus-packages/search-visible/open-default-inherited.accept.json` |
| `logic.unfold.lookup` | `litmus-packages/search-visible/another-type-same-module.accept.json`, `litmus-packages/search-visible/child-other-receiver.accept.json`, `litmus-packages/search-visible/free-caller-same-module.accept.json`, `litmus-packages/logical-unfolding/another-type.reject.json`, `litmus-packages/logical-unfolding/child-other-receiver.reject.json`, `litmus-packages/logical-unfolding/free-caller.reject.json` |
| `logic.fn.open.privacy` | `litmus-packages/search-visible/open-body-private.reject.json`, `litmus-packages/search-visible/open-body-public.accept.json` |
| `logic.prop.opaque` | `litmus/search-visible/prop-opaque-passed.accept.prvb`, `litmus/search-visible/prop-opaque-match.reject.prvb`, `litmus/search-visible/prop-opaque-search.reject.prvb`, `litmus/search-visible/prop-opaque-unfold.reject.prvb`, `litmus/search-visible/prop-opaque-arguments.reject.prvb`, `litmus/search-visible/prop-opaque-distinct.reject.prvb` |

Revised, in chapter 63's revisions section: `gen.trait.default.contract`,
`logic.rewrite.compare` (examples `unfold-each-layer.accept`,
`unfold-order.reject`), `logic.hole.linear.facts`, `logic.fn.opaque`,
`logic.hole`, `logic.hole.fact`, `logic.hole.linear`,
`logic.hole.linear.never`, `logic.unfold.defaults`, `logic.unfold.helpers`, `logic.unfold.lookup`
(examples `another-type-same-module.accept`, `child-other-receiver.accept`,
`free-caller-same-module.accept` in `litmus-packages/search-visible/`), `logic.unfold.context`,
`logic.unfold.scope`, `logic.unfold.open`, `logic.unfold.checked`,
`logic.unfold.dependencies`, `logic.unfold.diagnostic`,
`mod.vis.signature`, `mod.dependency.exposure`, `mod.spec.items`,
`mod.spec.final`, `syntax.fn`, `syntax.lex.contextual`. Their
examples are the ones above and the changed ones below.

### Expectation changes

Three, from the owner's choice of the module as the unit of body access
(2026-12-12 18:43Z): an implementation member opens by the same module
rule as a free fn, so the receiver and the kind of declaration no longer
matter. RFC 0008's three rejections that tested exactly that keep their
names and outcomes with new sources that the module rule still rejects;
their old sources move to new accepted examples:

- `logical-unfolding/another-type.reject`: its old source (another
  type's impl in the same module) is now
  `search-visible/another-type-same-module.accept`; its new source puts
  that impl in a sibling module.
- `logical-unfolding/child-other-receiver.reject`: its old source
  (another type's impl in a child module) is now
  `search-visible/child-other-receiver.accept`; its new source puts that
  impl in the parent module.
- `logical-unfolding/free-caller.reject`: its old source (a free fn in
  the same module) is now `search-visible/free-caller-same-module.accept`;
  its new source puts the free fn in a sibling module.

The earlier draft also changed RFC 0008's
`litmus-packages/logical-unfolding/equation-no-effect.reject.json`; with
the opening written as a rewrite it keeps its outcome and its source.

The decided examples that leave a helper closed in its own module
(`litmus/unfold-term/no-silent-open.reject.prvb`,
`litmus-packages/logical-unfolding/free-helper-stays-opaque.reject.json`
and the rest of chapter 22's examples) keep their outcome: a helper that
is not `open` stays closed there, and an equation opens nothing.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `open` is part of a logic fn's interface. Its body joins the fingerprint, like a signature that writes `unfold!` (`logic.unfold.dependencies`). |
| Contracts, logic and proofs | Holes prove more goals: `open` bodies, and applications named by `rewrite E => unfold!(E);`, are opened. Everything else stays closed, as the merged design says. The kernel is unchanged. |
| Ownership and permissions | None. A permission step cannot be `open`. |
| Erasure and runtime behavior | None: `open` and opaque propositions erase. |
| Modules, compilation and caching | A body seen by search is a recorded body dependency, as an explicit `unfold!` is (`logic.unfold.dependencies`). Fewer bodies in reach means fewer proofs re-checked after an edit. In a `spec mod` (RFC 0051), an `open` fn is a complete item written with its body, and that body resolves no name to the implementation (revised `mod.spec.items`, `mod.spec.final`). Chapter 51 already calls an item without its body an "open item", the reverse of `open logic fn`; chapter 51's prose term should be renamed (for example "body-less item") when this is accepted. |
| C interoperability | None. |
| Diagnostics | P0255 (misplaced `open`), P0258 (`open` differs between a trait's member and an implementation's), P0256 (match on an opaque proposition), P0257 (an `open` body naming a less visible declaration), P0250 (`unfold!` of an opaque proposition). A failed hole whose goal mentions a closed body names the fn and why (not `open`, or recursive) and suggests `rewrite E => unfold!(E);` or a lemma, never `open` (revised `logic.unfold.diagnostic`). |
| Trust model and Lean model | No new trust. The opaque proposition's `True` value is an existing kernel form. Lean's reference model of holes is untouched: it checks the proof elaboration writes. |
| Compile time | Search tries one more step (replacing an application by a seen body), and the active rewrites, `rewrite E => unfold!(E);` among them, apply as chapter 5 already says. The sealed set (closed fns) is one set for the program, not one per module; rewrites are local, so a cached comparison result is keyed by the rewrites in force where they bear on it. Unfolding shares terms and runs on demand, under a provisional cap of 64 unfoldings or 4096 nodes per goal, since nested `open` bodies that duplicate arguments can grow exponentially. The merged compiler sees every body, so far fewer bodies are unfolded. |

## Alternatives

- **Seal every logic fn, with no local opening (the build before
  this RFC).** 546 std declarations stop being covered. Every helper
  needs `unfold!` at each use, and an `unfold!` equation helps only
  where the goal matches it whole.
- **Stated openings** (the draft before 10:00Z): an equation
  `E === unfold!(E)` written in the declaration opens `E` for search.
  It needed rules on which equations count (lexical authority, reversed
  sides, lemmas, parameters, inner blocks), and gave an equation side
  effects that RFC 0046 says it has none of. `rewrite E => unfold!(E);` as a rewrite
  does the same work with an existing mechanism. Its one loss is order:
  rewrites apply as written, so unfolding goes outside in.
- **Seal only recursive fns.** 0 std declarations break, but nothing
  hides a helper's body from the rest of the program. The owner rejected
  it on 2026-12-12.
- **Module scope** (bodies seen in their module, `open` widens; the
  earlier draft of this RFC, agreed at 06:01Z and revised at 08:36Z).
  0 std declarations break with `std::logical` open. Whether a body is
  seen then depends on where the proof stands, the module boundary needs
  its own rule (descendants, impl receivers), and search caches need a
  scope per module. The owner preferred one rule on the fn.
- **Crate scope** (bodies seen anywhere in the crate). Same costs as
  module scope, and abstraction inside a crate is lost.
- **`open` decided by each implementation**, not by the trait (this
  RFC's draft of 08:4xZ). Through a bound no body is known either way,
  but then a trait author could not require implementations to be
  ergonomic to prove against, and an attribute-like per-impl choice
  would let an implementation change its signature. The owner chose the
  trait (08:58Z).
- **Search rewrites with any equation fact in scope.** More general,
  but every equation becomes a rewrite to try, with no bound on the
  steps. `rewrite E => unfold!(E);` is one rewrite the author writes.
- **A knob with levels** (`open(crate)`, Creusot style). `pub(..)`
  already says how far a name reaches, and the body goes with it.
- **An attribute `#[open]`**, a declaration kind `logic abbrev` (Lean's
  `abbrev`), or the word `transparent`. The owner chose the qualifier.
- **For body-less props: require arms**, which lets anyone who holds the
  arms' conditions forge the proposition. Or **an empty proposition**,
  which makes `match d {}` prove `False` from the trusted step:
  inconsistent.

## Prior art

- Verus: a public `spec fn` is `open` or `closed`. A closed body is
  visible only in its module. `#[verifier::opaque]` with `reveal` hides
  a body even there, and recursive fns unfold to a fuel bound.
  https://verus-lang.github.io/verus/guide/opaque.html,
  https://verus-lang.github.io/verus/guide/reference-reveal-hide.html
- Creusot: logic fns are opaque outside their module by default.
  `#[logic(open)]`, `open(crate)`, `open(super)` widen that, and
  `#[logic(opaque)]` hides a body everywhere.
  https://creusot-rs.github.io/creusot/guide/logic_functions/open.html
- Dafny: transparent by default. Recursive fns unroll with fuel,
  `opaque` and `reveal` opt out, and export sets choose `provides`
  (signature) or `reveals` (body) across modules.
  https://dafny.org/dafny/DafnyRef/DafnyRef
- F\*: transparent to SMT by default. `opaque_to_smt` and `reveal_opaque`
  opt out, and an interface file hides bodies from other modules.
- Lean: an `opaque` constant must have an inhabited type, so it
  stays consistent, as the opaque proposition's `True` does here.

Ours is stricter than Verus and Creusot by default: a body is closed in
its declaring module too, as Verus's `#[verifier::opaque]` makes it,
and `open` is the only widening. It differs in that recursive fns are never seen by search (no
fuel), the knob has no levels, and `rewrite E => unfold!(E);` plays the part of
Verus's `reveal`, for one application.

## Unresolved questions

In `issues/logic-body-visibility.md`:

None of S3, S4 and S5 is open: the owner decided all three on
2026-12-12 (see Summary). Examples that depend on S3:
`open-body-private.reject`; on S4: `unfold-explicit-proof.accept`;
on S5 (reversed: no statement): `unfold-statement.accept`, now written
with `rewrite`.

Measured before acceptance (scratch, see Summary): with `std::logical`
left open and the 228 compound-assignment declarations proving through
their two unfoldings, all 228 pass.

**Build sequence**, after acceptance: parser and resolution of `open`
(agent 1); `logic.fn.recursive`, the `open` test, `rewrite`
(with evaluation between rewrites) in elaboration's search; `open` on std's `std::logical` vocabulary
and rewrites to unfoldings in std's templates; opaque `prop` in elab
and Core; then the litmus examples, std coverage and compile time
measured against the current build. None of the examples above has run.
