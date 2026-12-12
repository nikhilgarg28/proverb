# RFC 0063: Which logic bodies proof search sees, `open logic fn`, and opaque propositions

- **Status:** proposed
- **Issue:** issues/logic-body-visibility.md
- **Supersedes:** none
- **Depends on:** RFC 0008 (explicit logical unfolding, proposed, built),
  RFC 0046 (`unfold!` names a body, accepted), RFC 0047 (linear
  arithmetic, proposed)

## Summary

The owner decided on 2026-12-12, in the thread on sealing logic fns
for proof search:

- **D1.** A logic fn's body is hidden from proof search everywhere if
  the fn is recursive. Only a written `unfold!` opens it.
- **D2.** A logic fn that is not recursive has its body seen by proof
  search inside its own module, and hidden outside it.
- **D3.** A binary qualifier, `open logic fn`, makes the body seen
  wherever the fn's name is visible. `pub` already says how far that is,
  so the qualifier takes no visibility level of its own.
- **D4.** A `prop` declared with no body (`prop Dead(k: Lifetime);`) is
  an opaque proposition. Only trusted declarations produce its proofs.

This RFC states those decisions as rules. It revises the opacity rules
of RFC 0008 and RFC 0046: `logic.fn.opaque` says a body is hidden "at
calls, including in its declaring module", and `logic.unfold.scope` says
"a goal is proved through a body only where `unfold!` names it". Both
are relaxed for non-recursive fns as D2 and D3 say. Nothing changes in
the kernel: it stays transparent, as decided on 2026-12-11 ("opaque only
in proof search"). Only the elaborator's proof search, which fills holes
(`logic.hole`), is affected.

Three choices are left to the owner in the issue, and the rules mark
the sentences that follow each recommendation:

- **S1.** Does "its own module" follow the access rules `unfold!`
  already has, descendant modules and an impl member's receiver context
  included? Recommended: yes.
- **S3.** May the body of a `pub open` fn name declarations less visible
  than the fn? Recommended: no.
- **S4.** Do seen bodies also count where a proof is passed to an
  expected type (`h: @(small(i))` where `@(i < 10)` is wanted), not only
  in a hole? Recommended: yes.

**What has run.** None of these rules is built. A scratch build of the
compiler (not committed) sealed bodies in search under several scope
rules and counted std's declarations that stop being covered on the
chapter 13 path. The module-scope rule approximated "the same module" by
path prefix, without descendants or receiver contexts:

| Rule tried | std declarations that stop being covered |
|---|---|
| every logic fn sealed (the unmerged sealing branch, `claude/search-sealing-wip`) | 546 |
| only recursive fns sealed | 0 |
| sealed outside the declaring module | 546 |
| sealed outside the declaring module, `std::logical` left open | 0 |
| sealed outside the declaring impl, `std::logical` left open | 228 |

S1's receiver rule was not modelled: the "declaring impl" row is not
it, since S1 lets `AddAssign for i128` see `Add for i128`'s members (one
receiver, one module), and those were the 228. The count under S1 is
expected to be 0 but has not been measured. The merged compiler
(`claude/project-thread-q5jiel`) still sees every body.

All 546 come from `std::prim` contracts that reach into `std::logical`'s
vocabulary: the `+ - * / %` impls on `Int` and `Nat`, `widen`, `pow2`,
`shl` and `shr`. Under this RFC, std marks those `open`.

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

Outside its module, a helper is part of what the module exports. If
every proof in a crate may lean on every body, a module cannot change a
helper's definition without breaking proofs it never sees. The module
boundary is where Verus and Creusot draw this line (see Prior art), and
it is the boundary `unfold!` already uses (`logic.unfold.helpers`).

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
logic fn next(n: Nat) -> Nat { n + 1 }

logic fn law(n: Nat) -> @(next(n) === n + 1) { _ }          // accepted: same module

// in module m (src/m/):
pub logic fn hidden(n: Nat) -> Nat { n + 1 }
pub open logic fn shown(n: Nat) -> Nat { n + 1 }

// in the root module:
logic fn a(n: Nat) -> @(crate::m::hidden(n) === n + 1) { _ }   // rejected: closed outside m
logic fn b(n: Nat) -> @(crate::m::shown(n) === n + 1) { _ }    // accepted: open

#[decreases(n)]
logic fn sum_to(n: Nat) -> Nat { if n === 0 { 0 } else { n + sum_to(n - 1) } }

logic fn c() -> @(sum_to(0) === 0) { _ }                   // rejected: recursive
logic fn d() -> @(sum_to(0) === 0) {
    let e = prove!(sum_to(0) === unfold!(sum_to(0)));      // e: sum_to(0) === 0
    _
}                                                          // accepted
```

A logic fn is *recursive* when its body calls it, or it declares
`#[decreases]` (`logic.fn.recursive`). Mutual recursion does not exist
(`logic.fn.total`). A fn whose body calls a recursive fn is not itself
recursive: its body is seen, and the recursive call in it stays closed.

Proof search *sees* a logic fn's body at a point when the fn is not
recursive, and either the declaration being checked may open it with
`unfold!` (`logic.unfold.helpers`, `logic.unfold.lookup`), or the fn is
`open` and its name is visible there (`logic.search.bodies`). Under S1
as recommended, "may open it with `unfold!`" is exactly today's access
rule: the declaring module and its descendants, and for an impl member,
an impl member with the same receiver in that module tree.

Where search sees a body, it may replace any application of the fn by
one layer of its body, as `unfold!` would, until no application of a
seen body is left. That ends: seen bodies are not recursive, and a call
of a trait member through a type parameter's evidence names the trait's
member, which stays closed (`logic.unfold.generic`), so no cycle through
dispatch is unfolded. Terms past the search's size limit fail the hole
with an error naming the limit, as `linear`'s caps do. Under S4, a proof
passed where another proposition is expected is compared the same way.
No search step, evaluation of facts included, unfolds a recursive fn,
even at numerals: `sum_to(0)` stays closed until `unfold!` names it. This
covers every step of the hole search: a known fact, `compute`, and
`linear` (`logic.hole`). The proof that elaboration writes is checked by
the kernel as before. The kernel unfolds every definition, so a seen
body needs no new kernel step.

Where search does not see a body, nothing changes from RFC 0046: the
application is opened only by a written `unfold!`, where the access
rules allow one.

### `open logic fn`

```
function    = (`trusted` string)? (`open`? `logic` | `extern`)? `fn` name generics?
              ..
```

`open` is a name everywhere except directly before `logic`
(`syntax.lex.contextual`). It may be written on a pure logic fn with a
body, free or an implementation member. Before `fn` alone it is a name,
so `open fn` is a syntax error. It is an error:

- on a recursive fn (P0255): its body is never seen by search;
- on a permission step or a declaration with no body (P0255);
- on a trait's member declaration: an implementation's member says for
  itself whether it is `open` (P0255).

An `open` fn's body is seen by search, and may be opened by `unfold!`,
wherever its name is visible and its implementation, for a member, can
be selected (`logic.unfold.generic`). Since its body is now part of what
other modules rely on, under S3 the body must name only declarations
whose effective visibility reaches as far as the fn's, as a signature
must (P0257, `logic.fn.open.privacy`). On a private fn `open` is allowed. Removing `open`, or changing an `open` fn's
body, is a breaking change for its users, like removing `pub`.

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
| `logic.fn.recursive` | `litmus/search-visible/recursive-sealed-at-home.reject.prvb`, `litmus/search-visible/recursive-by-unfold.accept.prvb`, `litmus/search-visible/calls-recursive.accept.prvb` |
| `logic.search.bodies` | `litmus/search-visible/module-helper.accept.prvb`, `litmus-packages/search-visible/other-module-sealed.reject.json`, `litmus-packages/search-visible/descendant-module.accept.json`, `litmus/search-visible/impl-member-from-free-fn.reject.prvb`, `litmus/search-visible/linear-sees-module-body.accept.prvb`, `litmus/search-visible/calls-recursive.accept.prvb` |
| `logic.fn.open` | `litmus-packages/search-visible/open-other-module.accept.json`, `litmus-packages/search-visible/open-member-other-module.accept.json`, `litmus-packages/search-visible/open-other-package.accept.json`, `litmus-packages/search-visible/open-recursive.reject.json`, `litmus-packages/search-visible/open-trait-member.reject.json`, `litmus-packages/search-visible/open-no-body.reject.json` |
| `logic.fn.open.privacy` | `litmus-packages/search-visible/open-body-private.reject.json`, `litmus-packages/search-visible/open-body-public.accept.json` |
| `logic.prop.opaque` | `litmus/search-visible/prop-opaque-passed.accept.prvb`, `litmus/search-visible/prop-opaque-match.reject.prvb`, `litmus/search-visible/prop-opaque-search.reject.prvb`, `litmus/search-visible/prop-opaque-unfold.reject.prvb` |

Revised, in chapter 63's revisions section: `logic.fn.opaque`,
`logic.hole`, `logic.hole.fact`, `logic.hole.linear`,
`logic.hole.linear.never`, `logic.unfold.helpers`, `logic.unfold.lookup`,
`logic.unfold.scope`, `logic.unfold.open`, `logic.unfold.checked`,
`logic.unfold.dependencies`, `logic.unfold.diagnostic`,
`mod.vis.signature`, `mod.dependency.exposure`, `mod.spec.items`,
`mod.spec.final`, `syntax.fn`, `syntax.lex.contextual`. Their
examples are the ones above and the changed ones below.

### Expectation changes

Twelve decided examples relied on a non-recursive body being closed in
its own module. Each keeps its question's point and its outcome: the
helper it opens or leaves closed becomes recursive, with an extra
argument `k` decreasing to a base case that holds the old body, and the
example uses it at `k = 0`. A recursive body stays closed to search
everywhere, so each still tests what `unfold!` alone opens. The question
says so.

- `litmus/unfold-term/no-equation-without-unfold.reject.prvb`
- `litmus/unfold-term/no-silent-open.reject.prvb`
- `litmus/unfold-term/signature-one-layer.reject.prvb`
- `litmus/logic-hole/linear-no-unfold.reject.prvb`
- `litmus-packages/code-organization/logic-opacity.reject.json`
- `litmus-packages/logical-unfolding/different-application.reject.json`
- `litmus-packages/logical-unfolding/equation-no-effect.reject.json`
- `litmus-packages/logical-unfolding/free-helper-stays-opaque.reject.json`
- `litmus-packages/logical-unfolding/nested-one-layer.reject.json`
- `litmus-packages/logical-unfolding/no-implicit-opening.reject.json`
- `litmus-packages/logical-unfolding/opening-does-not-escape.reject.json`
- `litmus-packages/logical-unfolding/same-constructor-distinct-applications.reject.json`

Unchanged and still rejected: `litmus/unfold-term/open-through-callee.reject.prvb`
(a free fn does not see an inherent member's body,
`logic.unfold.lookup`, S1);
`litmus-packages/logical-unfolding/wrapper-keeps-default-opaque.reject.json`
(an inherited trait default is never opened, `logic.unfold.defaults`);
`litmus-packages/logical-unfolding/changed-opened-body.reject.json`
(the body states a false equation).

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `open` is part of a logic fn's interface. Its body joins the fingerprint, like a signature that writes `unfold!` (`logic.unfold.dependencies`). |
| Contracts, logic and proofs | Holes prove more goals: non-recursive bodies in reach are seen. Recursive fns and bodies out of reach are unchanged. The kernel is unchanged. |
| Ownership and permissions | None. A permission step cannot be `open`. |
| Erasure and runtime behavior | None: `open` and opaque propositions erase. |
| Modules, compilation and caching | A body seen by search is a recorded body dependency, as an explicit `unfold!` is (`logic.unfold.dependencies`). Fewer bodies in reach means fewer proofs re-checked after an edit. In a `spec mod` (RFC 0051), an `open` fn is a complete item written with its body, and that body resolves no name to the implementation (revised `mod.spec.items`, `mod.spec.final`). Chapter 51 already calls an item without its body an "open item", the reverse of `open logic fn`; chapter 51's prose term should be renamed (for example "body-less item") when this is accepted. |
| C interoperability | None. |
| Diagnostics | P0255 (misplaced `open`), P0256 (match on an opaque proposition), P0257 (an `open` body naming a less visible declaration), P0250 (`unfold!` of an opaque proposition). A failed hole whose goal mentions a closed body names the fn and why: recursive, or closed outside its module (revised `logic.unfold.diagnostic`). |
| Trust model and Lean model | No new trust. The opaque proposition's `True` value is an existing kernel form. Lean's reference model of holes is untouched: it checks the proof elaboration writes. |
| Compile time | Search tries one more step (unfolding a seen body), bounded by the bodies in reach. The merged compiler sees every body, so the set shrinks. |

## Alternatives

- **Seal every logic fn (the build before this RFC).** 546 std
  declarations stop being covered. Every helper needs `unfold!` at each
  use.
- **Seal only recursive fns.** 0 std declarations break, but nothing
  hides a helper's body from the rest of the crate or from other crates.
  The owner rejected it on 2026-12-12.
- **Crate scope** (bodies seen anywhere in the crate). 0 in std, but
  std's vocabulary still needs `open` for user crates. Abstraction inside
  a crate is lost, and the knob only matters to library authors.
- **Impl or type scope.** 228 std declarations break: the assignment
  operators prove their contracts through the plain operator's `_ok`,
  which is in another impl.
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

Ours follows Verus and Creusot on the boundary and the knob. It differs
in that recursive fns are never seen by search (no fuel), and the knob
has no levels.

## Unresolved questions

In `issues/logic-body-visibility.md`:

- **S1.** Is "its own module" exactly `unfold!`'s access (descendant
  modules included; an impl member seen only from an impl member with
  the same receiver)? Recommended: yes. One boundary for both, and a
  descendant could already write `unfold!` there. Blocks
  `logic.search.bodies`.
- **S3.** Must an `open` body name only declarations at least as visible
  as the fn? Recommended: yes, as a signature must. Blocks
  `logic.fn.open.privacy`.
- **S4.** Do seen bodies count where a proof is passed to an expected
  type, as in a hole? Recommended: yes, so `_` and passing `h` agree.
  Blocks the (S4) sentences of `logic.search.bodies` and
  `logic.unfold.open`.

Examples that depend on S1 or S3 follow the recommendation:
`descendant-module.accept`, `impl-member-from-free-fn.reject` and
`open-through-callee.reject` (S1), `open-body-private.reject` (S3). If
the owner picks another option, they flip with it.

**Build sequence**, after acceptance: parser and resolution of `open`
(agent 1); `logic.fn.recursive` and the seen-body test in elaboration's
search; `open` on std's `std::logical` vocabulary; opaque `prop` in elab
and Core; then the litmus examples, std coverage and compile time
measured against the current build. None of the examples above has run.
