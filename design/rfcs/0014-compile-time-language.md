# RFC 0014: Language changes for development compile time

- **Status:** draft
- **Issue:** issues/compile-time-language.md
- **Supersedes:** none

## Summary

This RFC collects changes to the language that make development builds
cheaper to check, at the cost of more source text. The owner is going
through the candidates one at a time; each becomes a section of the design
as it is discussed. This draft contains the first, proof search. Sections
for the others are planned: name resolution that never searches,
conditional compilation only on items and modules, no import cycles
between modules with imports listed first, nothing about a function read
off its body, and budgets for evaluation at compile time.

For proof search the RFC proposes:

- **H1.** Every hole is filled before the core. The elaborator finds a
  proof term; the core and its Lean model check terms and never search.
  This is what `core.syntax.none`, `core.sound.kernel` and
  `logic.prove.procedure` already say; today's core does not conform.
- **H2.** A hole never applies a trait law. Code calls the law.
- **H3.** `linear` is given only the facts relevant to the goal. A dead
  branch that only unrelated facts rule out is written `unreachable(_)`.
- **H4.** `linear` returns a certificate, checked by the kernel through a
  certificate checker written in the logic and proved sound once.
- **H5.** `linear` becomes simplex with branch-and-bound over arbitrary
  precision, within a deterministic budget of steps.
- **H6.** `linear` decides `x != y` and natural subtraction by cases.
- **H7.** A failure reports a counterexample, or that the budget was
  reached.
- **H8.** Certificates are stored in RFC 0013's build store, keyed by the
  goal and its relevant facts, and re-checked when reused.
- **H9.** The search may take shorter routes, but finds nothing that the
  three steps of `logic.hole` would not find.

It revises `logic.hole`, `logic.hole.linear` and `logic.hole.narrow`. It
changes the recommendation for choices 3 and 4 of the open decision
`issues/linear-procedure-scope.md`. The figures below were measured with
the compiler at `1bbdbd7`; the examples are paper examples and have not run
under the proposed rules. Nothing is implemented.

## Motivation

### What the search costs

`spikes/proof-search-costs/` checks packages of 400 functions that each
discharge ten obligations of one kind:

| Step | Per obligation |
|---|---|
| A known fact | 1.6 µs |
| `compute` | 1.8 µs |
| `linear`, one fact | 2.7 µs |

The cost of `linear` grows with the facts in scope, whether or not they
bear on the goal:

| Facts in scope | 1 | 8 | 32 |
|---|---|---|---|
| All relevant (a chain `x0 < x1 < … < 100`) | 2.3 µs | 9.1 µs | 95 µs |
| One relevant, the rest unrelated | 2.3 µs | 6.6 µs | 68 µs |

Contracts in systems code put many range facts in scope: one per parameter
and per loop variable, and one for each call's guarantee. Every obligation
in the function pays for all of them, solved from scratch.

### The core searches

Holes in runtime code reach the core unfilled. `Term.provable` in
`lean/Proverb/Syntax.lean`, and `core/src/search.rs` in the compiler,
rewrite with known equalities, evaluate, look for the goal among the facts,
try three shortcuts, and finally run `linear` (`core/src/linear.rs`,
Fourier–Motzkin elimination). Four consequences:

- `logic.prove.procedure` says the kernel checks a procedure's term, so no
  procedure is trusted. The core produces no term: `linear` is trusted in
  practice.
- A missing fact is reported as a core rejection, at the callee's
  declaration rather than the call:

  ```
  error[P0900]: core rejected the program: f: call of need: cannot prove (not (lt 18446744073709551615 (add #x 1)))
   --> src/lib.prvb:1:4
  ```

- There is no proof to store, so `logic.hole.store` cannot apply to runtime
  code.
- The elaborator has a second search, for proofs in logical code
  (`elab/src/logic.rs`), with different steps.

### What `linear` misses

`linear` is not complete, and fails on goals that are true:

```
fn need(x: u64) needs(@(x + 1 <= 18446744073709551615)) { }
fn f(x: u64) needs(@(x < 18446744073709551615)) { need(x); }
```

This is rejected with the error above: coefficients are bounded by 2^62,
and the largest `u64` is above it. The same goal with constants below 2^62
is accepted. Case distinctions are made only when one side is already
ruled out, so three bits that must differ pairwise are not seen to be
contradictory:

```
fn need(x: u32) needs(@(x == 7)) { }
fn f(a: u32, b: u32, c: u32)
    needs(@(a <= 1), @(b <= 1), @(c <= 1), @(a != b), @(b != c), @(a != c))
{
    need(a);
}
```

This is rejected (`cannot prove (eq #a 7)`). Elimination is limited to 256
rows and 16 case splits, and none of the limits is in the rule.

### What holes do beyond the rule

The elaborator's search applies trait laws to the arguments in view. This
is accepted today:

```
trait Good {
    logic fn ok(n: Nat) -> Prop;
    logic fn law(n: Nat) -> @(Self::ok(n));
}

logic fn proved<T: Good>(n: Nat) -> @(T::ok(n)) { _ }
```

`logic.hole.narrow` says a hole never calls a lemma, and `gen.trait.laws`
says generic code uses a law by calling it. Candidates grow with the laws
in scope times the arguments in view.

Facts that contradict each other prove any goal, even when the goal shares
nothing with them:

```
fn need(x: u32) needs(@(x + 1 <= 100)) { }
fn f(x: u32, k: u32) needs(@(k < 2)) {
    if k > 5 { need(x); }
}
```

This is accepted today, because `linear` is given every fact in scope.

## Design

### 1. Proof search

#### H1: search runs before the core

The elaborator fills every hole, in logical and runtime code alike. For an
obligation it computes the facts in scope at that point, searches, and
attaches the proof term to the obligation. The core checks the term against
the facts it computes itself; it never searches. A failed search is an
error from the elaborator, at the obligation's position.

```
fn f(i: u32, j: u32, n: u32) needs(@(i < j), @(j < n), @(n <= 100)) {
    need(i);    // the elaborator finds a proof of `i + 1 <= 100`;
}               // the core checks it and searches for nothing
```

The facts at a point are already defined by the core's rules: contracts,
branch conditions, assignments and loops. The elaborator needs exactly the
same facts, so the compiler keeps one implementation of the fact flow and
uses it in both places. The core does not trust the elaborator: it checks
each term against facts it computes itself.

In the Lean model, `Term.provable` leaves the checker. The checker takes a
proof term for each obligation, as it does for logical definitions. The
current search stays in the model as a reference search used in
differential tests, outside the checker.

The three steps of `logic.hole` are unchanged. The first step, a known
fact up to evaluation, does not rewrite with known equalities
(`logic.eq.use`); `linear` applies them, so `p(x)` is `p(y)` for `linear`
when `x == y` is known.

#### H2: holes never apply trait laws

```
logic fn proved<T: Good>(n: Nat) -> @(T::ok(n)) { T::law(n) }   // accepted
logic fn proved<T: Good>(n: Nat) -> @(T::ok(n)) { _ }           // rejected
```

The elaborator's search drops trait-law application. A hole can still use
the conclusion of a law once it is a fact: `let h = T::law(n);` brings
`T::ok(n)` into scope for later holes.

#### H3: `linear` sees the relevant facts

After known equalities are applied, the goal's atoms are the arithmetic
subterms it treats as variables. A fact is relevant when it shares an atom
with the goal, or shares an atom with a relevant fact: the relevant facts
are the connected component of the goal in the graph of facts and atoms. A
fact with no atoms, such as `3 < 2`, is always relevant. A goal with no
atoms, such as `False`, is given every fact.

```
fn f(x: u32, k: u32) needs(@(k < 2)) {
    if k > 5 { need(x); }              // rejected: `k` does not reach `x`
}

fn f(x: u32, k: u32) needs(@(k < 2)) {
    if k > 5 { unreachable(_) }        // accepted: `False` sees every fact
}
```

Facts enter and leave scope with blocks. The component of each atom is
kept in a union-find with undo, updated as facts arrive and undone as they
leave, so relevance costs close to the facts' size. It changes nothing
when every fact is connected to the goal, as in a chain; the budget in H5
covers that case.

Relevance also means that adding a fact unrelated to a goal cannot make
the goal stop being proved, which a limit on all facts in scope allows
(choice 4 of `issues/linear-procedure-scope.md`).

A fact derived through a known implication, or one that mentions an atom
only inside a function application, is related to the goal exactly when it
shares an atom with it: relevance is syntactic, after evaluation.

#### H4: certificates checked by reflection

`linear` refutes the relevant facts together with the negated goal. Its
certificate is a tree:

- a **leaf** gives non-negative multipliers for the facts. Their sum is a
  constant inequality that is false, such as `0 <= -1`;
- a **branch** splits on an integer bound (`x <= c` or `x >= c + 1`), on
  an inequality (`x < y` or `x > y` for `x != y`), or on a natural
  subtraction (`a >= b` or `a < b` for `a - b`), and gives a tree for each
  side.

The standard library defines the problem, the certificate and a checker,
as logical code: `denote(p)` is the proposition a problem stands for, and
`check(p, c)` is a `Bool` computed by recursion over the certificate. It
proves once that `check(p, c) == true` implies that `denote(p)` is false.
The term for a hole applies that lemma to the problem built from the
facts, the certificate, and a proof by evaluation that `check` returns
`true`. The kernel checks it by unfolding `denote` and evaluating `check`.

The kernel's evaluation of natural literals must be fast enough for this.
The Rust kernel (`core/src/proof_kernel.rs`) already reduces addition,
multiplication and subtraction of literals with arbitrary-precision
arithmetic; comparison of literals is also needed, and the Lean model's
kernel needs the same. A certificate is a term that calls no procedure, so
`logic.hole.store` applies to it.

The soundness proof is checked like any other proof in the standard
library. If the logic cannot yet state or prove it when `linear` is built,
the core gets a certificate rule with a Rust checker in the meantime. The
rule is recorded in `design/TRUST.md`, and
`issues/linear-certificate-trusted-rule.md` tracks removing it once the
proof can be written.

#### H5: simplex with branch-and-bound

`linear` becomes the simplex procedure of Dutertre and de Moura over exact
rationals of arbitrary size, with branch-and-bound for integrality.
Fourier–Motzkin elimination can grow quadratically in rows with each
variable eliminated; that is why the current procedure stops at 256 rows.
Simplex keeps the problem's size and works incrementally, so facts can be
added and removed as scopes open and close, which matches H3's union-find.

The budget counts steps: pivots, branch-and-bound nodes and case splits. It
does not count time or the size of numbers, so a result is the same on
every machine, and the largest `u64` is no harder than 5. The procedure and
the budget are defined in the Lean model, and the compiler's procedure is
tested against it. The number is set by measurement: it is a fixed
multiple of the most that any program in the repository's corpus needs.

#### H6: case analysis

An inequality `x != y` among the facts, or the negated goal `x == y`, is a
disjunction `x < y || x > y`. A natural subtraction `a - b` is `a - b`
exactly when `a >= b`, and `0` otherwise, as the kernel's `Nat.sub`
computes it. The procedure splits on these
only when the current solution violates them, as an SMT solver does, so a
fact `x != y` costs nothing until it matters. Every split counts against
the budget.

```
// accepted: a, b, c are bits, and three bits cannot differ pairwise
fn f(a: u32, b: u32, c: u32)
    needs(@(a <= 1), @(b <= 1), @(c <= 1), @(a != b), @(b != c), @(a != c))
{ need(a); }

// rejected: a = 0, b = 1 satisfies every fact
fn g(a: u32, b: u32) needs(@(a <= 1), @(b <= 1), @(a != b)) { need(a); }
```

This chooses option B for choice 3 of `issues/linear-procedure-scope.md`
(search combinations up to a limit), and replaces option B of choice 4 (a
decision procedure) with H5.

Choices 1 and 2 of that issue were made because the core's terms carry no
types, so `linear` cannot tell a `Nat` from an `Int`. After H1 the search
runs in the elaborator, which knows the type of every atom. `linear` can
then take `0 <= x` for an atom of type `Nat` (choice 1, option B) and give
a natural subtraction its exact value in both cases, where today the case
`a < b` says only that the difference is at most zero. This RFC
recommends both, as part of H6.

#### H7: failure reports

When the relevant facts and the negated goal have an integer solution, the
error gives it in source terms:

```
error: cannot prove `a == 7`
 --> src/lib.prvb:4:5
  |
4 |     need(a);
  |     ^^^^^^^ required by `need`
  = note: fails when a = 0, b = 1
```

When the budget is reached, the error says so, gives the number of
relevant facts, and suggests an intermediate `prove!` or a smaller
function. When the goal fails with the relevant facts but all
the facts in scope contradict each other, the error suggests
`unreachable(_)`. That check runs only after a failure, so it costs nothing
in a program that compiles.

#### H8: a proof store

Certificates are stored in RFC 0013's build store (its decision W11). The
key is the procedure's version, the goal and the relevant facts, after
evaluation, with atoms renamed in order of first occurrence. The value is
the certificate. Before searching, the elaborator looks up the key. A hit
is re-checked by the kernel; if it fails, the elaborator searches as
before. A wrong or stale entry can cost time but cannot make a wrong
program pass, so the store can be shared between machines, unlike check
receipts, which W11 reads only from the local store.

What already exists:

- `core/src/check_memo.rs` skips checking a runtime body whose text and
  callees' signatures are unchanged;
- `elab/src/replay.rs` stores admitted logical definitions.

The store adds reuse at the grain of one obligation: an edited body
searches again only for the obligations that changed, and a clean build
with a shared store searches only for new ones.

Storing costs a hash and a lookup, on the order of a microsecond, which is
as much as finding a fact. Only certificates whose search exceeded a
threshold of steps are stored; trivial ones are found again. The threshold
and the benefit are measured after H3 and H5, before the store is built.

A package could also ship its certificates, so that its dependents never
search its holes. This is not proposed.

#### H9: shorter routes

The elaborator's search does not run the three steps literally. It also
takes a conjunct of a fact, proves each side of a goal `P && Q`, assumes
`P` for a goal `P ==> Q`, applies a known `P ==> Q` to a `P` already in
scope, uses `Eq.refl`, and stops at a known `False` or a Boolean
contradiction. Each of these is a fast path: the first step or `linear`
would find the same proof, because `linear` handles the propositional
connectives and treats a proposition it does not decide as an atom.

`logic.hole` says so: the search may take a shorter route, but never finds
a proof that the three steps would not. Two of today's routes fail that
test and go: applying a trait law (H2), and a Boolean contradiction among
facts unrelated to the goal (H3). Instantiating a quantifier already fails
it under `logic.hole.narrow`.

Listing the routes in the rule was considered. It would describe the
implementation rather than the language, and each route is cheap: applying
an implication is a lookup of its premise among the facts, not a search
over pairs of facts.

### 2. Name lookup

`spikes/name-lookup-costs/` measures each way a name is found implicitly.
Most cost little. Lexical scopes, the prelude, impl selection (keyed by the
type, since there are no blanket implementations) and the first segment of
a path are lookups in tables. Glob imports are the exception:

| Style, 4,000 functions, 10,000 calls | Resolve |
|---|---|
| qualified paths | 8.8 ms |
| named imports | 26 ms |
| `use crate::libN::*` for 50 modules | 112 ms |
| a facade of `pub use crate::libN::*`, imported by `use crate::facade::*` | 510 ms |

#### G1: no glob imports

A glob makes every unqualified name not found locally a search of every
globbed module, with shadowing and ambiguity rules, and it is why the
import index is built in rounds until nothing changes. Once RFC 0013's W2
keys each item by what its lookups consulted, each unqualified use under
globs also depends on the name's absence from every globbed module.

Proposed: `use path::*` is removed, for modules and for enum variants.
Code names what it imports, or imports a module and qualifies:

```
use app::shapes::{Circle, Square};
use app::color::Color::{Red, Green};
use app::math as m;              // then m::add(a, b)
```

A re-export is named. `pub use crate::lib0::{parse, Token};` re-exports two
items; `pub use crate::lib0;` re-exports the module, and clients write
`facade::lib0::parse`. A facade that collects a whole module's contents
lists them. A prelude of the package's own is a module whose clients
import from it by name.

What is given up: short imports of large modules, enum variants in scope
all at once, and facades that pick up new items without being edited. A
facade that lists its names changes when an item is added, as a
signature does anyway.

Enum-variant globs are removed too: with `use Color::*`, removing `Red`
turns a match arm `Red => ..` into a binding that matches everything
(`mod.names.pattern`). A named import of `Red` fails instead. Whether a
bare name in a pattern should always bind is recorded separately in
`issues/pattern-names-always-bind.md` and is not part of this RFC.

#### Found on the way

Three costs are in the implementation, not the language:

- Trait method calls make the core check grow with calling functions
  times trait methods: 728 ms against 22 ms for the same methods inherent,
  at 50 trait methods and 5,000 calls, and 43.8 s at 2,000 methods
  (`issues/trait-calls-core-check-cost.md`).
- Method lookup scans every implementation of the receiver's type: type
  checking dot calls takes 210 ms against 61 ms inherent
  (`issues/method-lookup-index.md`).
- The import index is built in rounds on one thread; without globs it can
  be resolved per module (`issues/import-index-without-rounds.md`).

### 3. Configuration

`#[cfg]` may remove almost any form, and inactive code is never checked
(`cfg.selection`). Today a change of configuration is a cold build: on a
4,000-function package with no `cfg` at all, switching from dev to release
recomputes every typed body and core check, because the configuration is in
every key. The common case is the edit loop of build and test: test code is
gated item by item and is a small part of the package, yet a test build
shares nothing with the build before it.

#### C0: key items by their selected text (implementation)

An item's key is the hash of its text after selection, with the lookups it
consulted and the target facts it reads (RFC 0013, W2), not the whole
configuration. Two configurations that leave an item unchanged then share
its typed body, core check and proofs. This needs no language change and
gives most of the reuse between build and test
(`issues/configuration-in-every-key.md`).

#### C1′: nothing in a signature is gated

`cfg` may gate modules, items, impl members, statements and expressions,
but nothing inside a declaration's signature: not a parameter, generic
parameter, bound, contract clause, field, variant or trait member. An item
that exists has the signature written; configuration only decides whether
it exists.

```
#[cfg(unix)]    pub fn page() -> usize { 4096 }      // accepted: two items
#[cfg(not(unix))] pub fn page() -> u32 { 4096 }

pub fn f(x: u32, #[cfg(debug_assertions)] trace: bool) -> u32 { x } // rejected
```

Under C0 alone, a gated field or parameter makes the signature differ
between configurations, and every item that depends on it differs with it.
C1′ confines what configuration can change to whether items exist, which
the lookup keys already record. A per-configuration field becomes a field
of a gated type alias or two gated structs; a per-configuration parameter,
two gated functions.

#### C2: one public surface (deferred)

A stronger rule would make a module's public items and their signatures the
same in every configuration, with a body per target, as
`design/compile-time.md` sketches. It would share signatures and every
dependent's checks across targets and features, but it forbids
feature-gated public API and needs a mechanism for per-target bodies. For
build and test it adds nothing over C1′. Deferred, possibly for good.

### 4. Module cycles and import placement

Modules in one crate may depend on each other in cycles (`mod.cycles`), and
`use` may appear anywhere, including in blocks (`mod.use.file`). Neither is
changed.

- **Imports at the top of a file** would let a scheduler find a file's
  dependencies before parsing its bodies. It does not: bodies name other
  modules directly (`crate::b::f()`, `super::g()`), parsing is parallel and
  cheap, and a block-local `use` affects only its own body.
- **No module cycles (M2, deferred).** Making modules compilation units in
  dependency order, as Go's packages are, pays only when cyclic groups of
  modules are large. The compiler can get the same parallelism by grouping
  the modules in each cycle and building import tables, signatures and
  layouts group by group (`issues/module-group-scheduling.md`). Without
  globs (G1) the incidental edges that make groups large are fewer. M2 is
  revisited if real code shows large groups.

Without `use super::*`, a test is written in the module it tests, as a
module-level `#[test]` function, or names what it uses through an alias of
the parent (`use super as p;`).

### 5. Nothing read off bodies

Already the rule: an item is checked against declarations only
(`mod.check`), its exported guarantees come from its declaration
(`mod.declaration.complete`), a logic function is opaque at calls unless
explicitly unfolded, which is recorded as a dependency (RFC 0008),
linearity is never inferred from fields, and type inference stays inside a
body. Closures, which are local to their body, constant initializers and
release inlining are the only places a body is read. Nothing is changed;
the remaining gap is the implementation's program-wide keys (RFC 0013, W2).

Automatic deref at a dot (`ops.deref.dot`) was also considered under name
lookup and is kept as it is: it costs one failed member lookup per layer.

### 7. Unused declarations

Go and Zig reject unused imports, and Rust warns on unused parameters and
locals. Each unused name is an edge or an obligation that costs something
and does nothing.

#### U1: an unused import is an error

`mod.use.unused`: a named import whose binding is not used in its scope is
an error, and so is an anonymous trait import through which no method is
resolved. A re-export counts as used. Configuration is applied first, so
an import used only by test code is gated with it:

```
use crate::math::add;                 // rejected if nothing uses `add`
pub use crate::math::add;             // accepted: a re-export

#[cfg(test)]
use crate::math::add;                 // the import of a test-only use
#[test]
fn adds() { assert(add(1, 2) == 3); }
```

Every import is then a real dependency. Under RFC 0013's per-item keys an
import edge that nothing uses can still make a module's lookups depend on
another module; rejecting it keeps the recorded dependencies exactly the
ones the code has. The fix is mechanical, so the compiler suggests it.

#### U2: unused parameters, `needs` entries and locals are warnings

A parameter, an entry of `needs` and a local that the body does not use is
warned about, unless its name begins with `_`. An entry of `needs` is used
when a proof found or written in the body refers to it, or when its
permission is used, passed on or returned; with H1 and H4 the elaborator
knows which facts each proof refers to. An unused `needs` entry costs every
caller an obligation to prove or a permission to supply, and puts a fact in
scope for every hole of the body. An unnamed entry is silenced by naming it
`_h: @(..)`.

These are warnings, not errors, so code under construction still builds.
They are diagnostics rather than rules of acceptance, and are specified with
the diagnostics, not in a chapter of the language.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole` | `litmus-packages/proof-search/relevant-chain.accept.json`, `litmus-packages/proof-search/unreachable-sees-every-fact.accept.json`, `litmus-packages/proof-search/unrelated-contradiction.reject.json` |
| `logic.hole.linear` | `litmus-packages/proof-search/relevant-chain.accept.json`, `litmus-packages/proof-search/unreachable-sees-every-fact.accept.json`, `litmus-packages/proof-search/three-distinct-bits.accept.json`, `litmus-packages/proof-search/large-constants.accept.json`, `litmus-packages/proof-search/unrelated-contradiction.reject.json`, `litmus-packages/proof-search/two-distinct-bits.reject.json` |
| `logic.hole.narrow` | `litmus-packages/proof-search/law-by-name.accept.json`, `litmus-packages/proof-search/law-by-hole.reject.json` |
| `cfg.placement` | `litmus-packages/configuration-signatures/whole-items.accept.json`, `litmus-packages/configuration-signatures/gated-parameter.reject.json`, `litmus-packages/configuration-signatures/gated-field.reject.json` |
| `mod.use.unused` | `litmus-packages/unused-imports/used.accept.json`, `litmus-packages/unused-imports/re-export.accept.json`, `litmus-packages/unused-imports/unused.reject.json`, `litmus-packages/unused-imports/used-only-in-tests.reject.json` |

With the compiler at `1bbdbd7`, `relevant-chain` and `law-by-name` are
accepted as expected; `unrelated-contradiction` and `law-by-hole` are
accepted and would be rejected; `three-distinct-bits` and
`large-constants` are rejected and would be accepted; `two-distinct-bits`
is rejected as expected. `unreachable(_)` is not yet translated.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | Holes find fewer proofs from unrelated facts and no proofs from trait laws, and more from case analysis and large constants. Programs that relied on the former need `unreachable(_)` or a call to the law. |
| Ownership and permissions | None: permissions are not facts given to `linear`. |
| Erasure and runtime behavior | Certificates are erased. `ops.checked.elide` uses `linear` with the same relevance and budget; when the budget is reached, the check stays. |
| Modules, compilation and caching | The search moves from the core stage to elaboration. H8 adds a proof namespace to RFC 0013's store, and its keys follow RFC 0013's W2 dependency rules. |
| C interoperability | None. |
| Diagnostics | Failures come from the elaborator at the obligation, with a counterexample or a budget report, instead of P0900 at the callee. P0900 for a missing proof becomes an internal error. |
| Trust model and Lean model | `linear` leaves the trusted base, replaced by the kernel's evaluation of `check` and a checked soundness proof. `Term.provable` leaves the model's checker. |

## Alternatives

- **Keep the search in the core.** `linear` stays trusted in practice,
  missing facts stay core rejections, and there is no proof to store.
- **Keep every fact, and add only a budget.** The cost of unrelated facts
  stays, and they use up the budget.
- **Require cited facts everywhere.** Most obligations are a known fact or
  one step of `linear`; citing for them costs text and gains little once
  relevance is in place.
- **A floor in the specification instead of the procedure (H5).** The
  specification would promise only that every problem with at most so many
  relevant facts and atoms is decided, and leave the procedure and the
  budget above that to the implementation. The algorithm could then change
  without a language change, but a program that relies on more than the
  floor could stop compiling when it does.
- **Keep Fourier–Motzkin with larger limits.** Its growth is the reason
  for the limits.
- **The Omega test.** Decides integer problems without branch-and-bound,
  but the dark and grey shadows that make it complete are intricate; Lean's
  `omega` omits them and is incomplete as a result.
- **A certificate rule in the core.** Smaller terms and faster checking;
  adds a trusted checker. This is the fallback in H4.
- **Terms built from arithmetic lemmas.** Needs no reflection, but the
  term grows with the certificate times the size of the facts, and the
  kernel checks every step.
- **An external SMT solver.** Larger trusted base, a native dependency in
  the compiler, and answers that vary with its version and heuristics.

## Prior art

- Lean 4's `omega`
  ([documentation](https://lean-lang.org/doc/api/Lean/Elab/Tactic/Omega.html))
  decides integer and natural linear arithmetic and produces proof terms.
  It omits the dark and grey shadows, so it can fail on unsatisfiable
  problems.
- B. Dutertre and L. de Moura, "A Fast Linear-Arithmetic Solver for
  DPLL(T)", CAV 2006: the incremental simplex used in Yices and Z3, with
  backtracking that matches scopes.
- F. Besson, "Fast Reflexive Arithmetic Tactics: the linear case and
  beyond", TYPES 2006: certificates checked by a verified checker inside
  Coq, the basis of `lia` and `lra`.
- Dafny, F* and Verus send the context to an SMT solver and let users hide
  definitions to control cost and stability. H3 limits the context by
  default instead.

## Unresolved questions

The decisions are in `issues/compile-time-language.md`. In discussion the
owner agreed with H1 to H9, G1, C1′, U1 and U2 as written, deferred C2 and
M2, and dropped cited facts. What remains open:

- **H5:** the budget's number, set by measurement.
- **H8:** the threshold for storing, and whether to build the store at all,
  after H3 and H5 are measured.
- **H4:** whether the soundness proof can be written when `linear` is
  built, or the interim certificate rule is needed.
- **U2:** where unused-name warnings are specified, with the diagnostics
  (`design/diagnostics.md`).

Cited facts (`prove!(goal) by linear(h1, h2)`), and names for the facts
that branches, loop exits, `match` arms and `&&` give, are left to a later
RFC.

Implementation sequence, Lean model first:

1. In the Lean model, take `Term.provable` out of the checker; obligations
   carry proof terms. Define the problem, the certificate, `check` and its
   soundness, with literal comparison in the kernel.
2. In the compiler, share the fact flow between the elaborator and the
   core. The core checks obligation terms; P0900 for a missing proof
   becomes internal.
3. In the elaborator: relevance by union-find, simplex with
   branch-and-bound and certificates, case splits, counterexamples; drop
   trait-law application, and remove any route that finds what the three
   steps would not (H9).
4. Migrate the corpus: count and fix the programs that relied on unrelated
   contradictions or on trait laws applied by holes.
5. Measure with `spikes/proof-search-costs/` and decide H8.

Verification: the fixtures above; differential tests of the compiler's
procedure against the Lean model on random problems, extending the
randomized test in `core/src/search.rs`; random certificates against the
checker; and the spike's figures before and after.
