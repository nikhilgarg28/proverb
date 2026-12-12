# RFC 0008: Explicit logical unfolding in implementation contexts

- **Status:** proposed
- **Issue:** issues/trait-law-implementation-opacity.md
- **Supersedes:** none

## Summary

Propose one proof-body access rule for inherent and trait implementations:
methods of the same canonical receiver constructor in a module or its
descendants may open a logical member explicitly supplied in that module.
The permission is directional: parents and siblings gain no reciprocal access.
A visible, uniquely resolved pure logical member can be opened only with
`unfold!(f(args))`, returning a regular equality proof. Inherited defaults and abstract bound calls stay opaque.
Ordinary free logical functions use their declaring module and descendants,
without the receiver restriction, and also require explicit opening. No
implicit source-body unfolding remains.

The owner authorized implementation assuming this RFC will be accepted, then
selected a proof-producing expression usable directly with ordinary rewrite
and substitution. The complete RFC remains proposed pending publication and review. It changes the
same-file implicit logical evaluation policy as well as trait opacity, and
adds explicit body dependencies to the declaration-only compilation policy. It uses resolved logical module identities and ordinary visibility without
prescribing file-private defaults or loading syntax. It does not adopt the
rest of proposals #57 or #60. The module/descendant wording is intended to work
with the owner's parallel Rust-like code organization changes.
It does not implement parsing, proof checking or generics. It is a separate
design branch stacked on #44; PR #59 remains the generic build. RFC 0008 is
unused among inspected main/open PRs; older unrelated 0006/0007 collisions
are not resolved by this proposal.

## Motivation

An implementation needs its own relation definition to prove its laws. That
need also arises for inherent methods and for runtime contract proofs. A
trait-only exception forces closely related helpers into an artificial boundary.
Making every body visible to its whole module would allow unrelated callers
to depend on implementation details. Implicit unfolding obscures dependencies
and makes a visibility failure look like unsuccessful proof search.

Proposed syntax, not executable evidence:

```proverb
struct Meter {}
impl Meter {
    pub logic fn relation(a: Nat, b: Nat) -> Prop { a <= b }
}
trait Ordered {
    logic fn le(a: Nat, b: Nat) -> Prop;
    logic fn refl(a: Nat) -> @(Self::le(a, a));
}
impl Ordered for Meter {
    logic fn le(a: Nat, b: Nat) -> Prop { Self::relation(a, b) }
    logic fn refl(a: Nat) -> @(Self::le(a, a)) {
        rewrite Self::le(a, a) => Self::relation(a, a) using unfold!(Self::le(a, a));
        rewrite Self::relation(a, a) => (a <= a) using unfold!(Self::relation(a, a));
        _
    }
}
```

Both blocks belong to `(this module, Meter)`. The two openings are explicit;
the first does not silently open `relation`. An inherent method could open
`le` in the same way. The helper could live in a second file of this module
subject to normal declaration visibility. Moving the proof into a descendant
module preserves authority to open the ancestor definition. Moving it to a
sibling or ancestor does not. A free function calling Meter does not become
part of an implementation context.

## Design

### Context identity and selection

The context's type key is the receiver's resolved outer nominal constructor
or primitive/built-in constructor, not its spelling, layout or logical model.
Thus different impl blocks for `Wrap<T>` and `Wrap<u32>` in one module share
an authorization context. They do not share applicability: selecting a body
for `Wrap<T>` must already be valid with T abstract. No desired proof, output
type, logical identity or release specialization reverse-selects an impl.
Canonical aliases preserve keys; unrelated constructors with the same layout
remain different. Modules belong to one resolved crate/compilation-unit tree;
sharing a package or path spelling does not merge those trees. Logical/type
arguments remain on the full selected declaration application and its equation.

The opening module must equal or descend from the body's actual defining module.
For a body in `m`, implementations for the same receiver in `m::child` and
`m::child::grandchild` qualify; code in `m` cannot thereby open a body defined in
`m::child`, and a sibling cannot open it either. A shared ancestor is not enough.
Imports, aliases and re-exports preserve definition origin and do not widen this
permission. Same-module inherent/trait symmetry is unchanged. A child trait
implementation must still satisfy the language's ordinary placement rule.

The current definition must itself be an implementation member. This includes
runtime methods' proof obligations and pure logical methods. A lexical proof
block retains that context; a separately declared helper does not inherit it
from the caller. Generic implementations use only their declared bounds.
Inherent implementation placement and trait coherence remain unchanged.

### Proof-producing applications and folding

`unfold!(call)` is a built-in logical expression, not a statement or a general
macro mechanism. It returns a checked proof of `call === instantiated_body`.
The `!` makes body access visually explicit, and parentheses let the expression
appear directly in any ordinary proof-value position:

```proverb
logic fn next(n: Nat) -> Nat { n + 1 }
logic fn next_law(n: Nat) -> @(next(n) === n + 1) {
    unfold!(next(n))
}
logic fn next_reflexive(n: Nat) -> @(next(n) === n + 1) {
    let h = unfold!(next(n));
    rewrite next(n) => n + 1 using h;
    _
}
// Equivalently, request the equation where the rewrite consumes it:
// rewrite next(n) => n + 1 using unfold!(next(n));
```

The equality is `===`, never overloaded `==`. It is valid at the function's
logical result type. A Prop-valued call yields equality of propositions, not
an assertion that either side holds. Its equation is checked against the
supplied definition, so propositional extensionality is not needed to create
it. Existing equality transport, `sym`, `trans`, `congr`, `subst` and `rewrite`
provide its uses without an extra trusted principle or a special unfold lemma
class. Reversing the equation provides folding. This design does not require
an implicit equality search procedure or a new fold primitive.

The expression selects one named declaration and one fully instantiated call.
Declaration paths, aliases and uniquely resolved methods qualify; indirect
function values do not authorize body lookup. Ordinary beta, let and match
reduction remains available. All call obligations precede the access check.
Captured versions are frozen, and introduced helper calls stay opaque.

Obtaining an equation has no ambient comparison effect. A named proof of an
equality introduces no general automatic rewriting. Ordinary `logic.eq.use`
behavior remains, including linear arithmetic using equal atoms. `rewrite` supplies the
existing ordered, lexical comparison effect, including its exact-term and
nonrecursive-right-hand-side restrictions. An equation can instead be passed
to a regular helper, returned from a block, or exposed by a lemma. Neither its
scope nor its later use grants authority to obtain additional body equations.
Public signatures must satisfy ordinary visibility, including names occurring
in an exported equation. Body-dependent proofs retain their dependencies.

For example, `let h = { unfold!(next(n)) };` retains the equation after the
block, while a rewrite performed inside that block ends there. Mutation does
not change an equation about an earlier captured version. Explicit proofs
relating versions can be used through the ordinary equality rules.

### Privacy and helper closure

Normal name, member, field and signature visibility is checked independently.
Body authority neither changes name visibility nor permits an otherwise
inaccessible field read. Opening a visible member across files does intentionally
make its logical definition available for proofs in that context. Any internal
identities remain those resolved at its definition site; caller shadowing cannot
capture them. Inaccessible internal helper names cannot be written or opened
by the caller. The checker must preserve such opaque dependencies when carrying
the checked equation, rather than importing or opening all related definitions.

Ordinary free logic functions use their defining module and descendants and
require explicit opening. An implementation member additionally requires the
same receiver constructor; an unrelated free caller does not acquire that
permission merely by being in the module. Physical file placement is not an
unfolding boundary. Name lookup and the language's separately defined visibility
rules still apply; no new default-private spelling is prescribed here.
This is an intentional proposed restriction, not a backward-compatible trait
extension. Existing proofs using implicit evaluation need explicit openings,
relocation into an authorized context, or a declared lemma. Existing decided
fixtures are not changed while this RFC remains unaccepted.

### Defaults and generic dispatch

A trait default is checked with abstract Self. It cannot open another default
because that method can be overridden. An inherited default does not acquire
its inheriting implementation's context, even if its selected body is known or
its declaration is in an otherwise authorized module. An explicit override is an ordinary
supplied definition for this purpose. Opening a local wrapper around a default
leaves the default call opaque. A stronger declared contract or an explicit
operation body is the escape hatch; this adds no new override syntax.

Calls supplied solely through `T: Trait` remain abstract. Merely knowing a
receiver's nominal outer constructor does not grant a dictionary's body. Both
profiles enforce the same source rules. Backend inlining is independent and
cannot add proof facts to source checking. This RFC does not settle macro or
constant-evaluator policy in other proposals.

### Proof admission and compilation

Only checked pure logical definitions supply equations. Runtime operations,
permission steps, absent/trusted bodies and incomplete definitions cannot.
Logical totality and acyclic proof admission are prerequisites: a relation
cannot use the very law whose proof is trying to open that relation. Existing
structural/measure recursion keeps its separate totality checks.

The compiler records body dependencies exactly where explicit openings occur.
Changing an opened definition invalidates dependent proofs, including across
files and descendant contexts; opening other dependent bodies carries their dependencies.
Callers using unchanged declared contracts/laws need not recheck their proofs.
They can be checked against signatures, but the complete program cannot be
admitted until all implementation evidence has checked. No module ancestry
crosses crate/compilation-unit boundaries; external signatures need no body
payload even for distinct crates in one package. This is a narrow
exception to the existing `mod.check` and performance record's independent-item
claim, and is made explicit in the proposed rule patches.

An opening creates no runtime representation, counter, branch or dictionary
entry. Compile-time cost is bounded by explicit body/call dependencies, not
promised to be zero. The model/core design must check the supplied definition
and generated equation; an arbitrary metadata tag or assumed equality is not
authority. No new trusted function or source-to-core preservation claim is made.

### Diagnostics

Opening outside `(app::metrics, Meter)` should point to the expression and the
definition and say whether the receiver or module ancestry differs, while an
inaccessible helper fails ordinary visibility first. An inherited default reports that no supplied body
belongs to the current implementation context. A bound-only call reports that
only its contract is available with the current parameters. Missing explicit
opening in an otherwise authorized context remains an opaque-proof failure,
with a suggestion to open that exact call. No numeric diagnostic code is
reserved until the implementation adds its tested diagnostic page.

## Rules

All outcomes below are proposed paper requirements. New expressions are marked
unparsed until implemented. Metadata checks do not execute their semantics.

| Rule | Examples |
|---|---|
| `logic.fn.opaque` | `litmus-packages/logical-unfolding/explicit-free-helper.accept.json`, `litmus-packages/logical-unfolding/free-helper-another-file.accept.json`, `litmus-packages/logical-unfolding/free-helper-child-module.accept.json`, `litmus-packages/logical-unfolding/free-helper-sibling-module.reject.json`, `litmus-packages/logical-unfolding/free-helper-stays-opaque.reject.json`, `litmus-packages/logical-unfolding/no-implicit-opening.reject.json` |
| `gen.trait.default.contract` | `litmus-packages/logical-unfolding/free-caller.reject.json`, `litmus-packages/logical-unfolding/inherent-to-trait.accept.json`, `litmus-packages/logical-unfolding/inherited-default.reject.json`, `litmus-packages/logical-unfolding/supplied-override.accept.json`, `litmus-packages/logical-unfolding/trait-to-inherent.accept.json` |
| `gen.compile` | `litmus-packages/logical-unfolding/bound-only-dispatch.reject.json`, `litmus-packages/logical-unfolding/generic-receiver.accept.json` |
| `mod.check` | `litmus-packages/logical-unfolding/changed-opened-body.reject.json`, `litmus-packages/logical-unfolding/checked-definition.accept.json`, `litmus-packages/logical-unfolding/same-context-across-files.accept.json` |
| `mod.declaration.complete` | `litmus-packages/logical-unfolding/free-caller.reject.json`, `litmus-packages/logical-unfolding/inherent-to-trait.accept.json` |
| `logic.unfold.context` | `litmus-packages/logical-unfolding/alias-context.accept.json`, `litmus-packages/logical-unfolding/another-module.reject.json`, `litmus-packages/logical-unfolding/another-type.reject.json`, `litmus-packages/logical-unfolding/child-implementation.accept.json`, `litmus-packages/logical-unfolding/child-import-alias.accept.json`, `litmus-packages/logical-unfolding/child-other-receiver.reject.json`, `litmus-packages/logical-unfolding/child-trait-implementation.accept.json`, `litmus-packages/logical-unfolding/cross-trait-context.accept.json`, `litmus-packages/logical-unfolding/grandchild-implementation.accept.json`, `litmus-packages/logical-unfolding/inherent-to-trait.accept.json`, `litmus-packages/logical-unfolding/same-constructor-distinct-applications.reject.json`, `litmus-packages/logical-unfolding/same-context-across-files.accept.json`, `litmus-packages/logical-unfolding/separate-inherent-blocks.accept.json`, `litmus-packages/logical-unfolding/sibling-implementation.reject.json`, `litmus-packages/logical-unfolding/trait-to-inherent.accept.json` |
| `logic.unfold.lookup` | `litmus-packages/logical-unfolding/another-module.reject.json`, `litmus-packages/logical-unfolding/another-type.reject.json`, `litmus-packages/logical-unfolding/child-implementation.accept.json`, `litmus-packages/logical-unfolding/child-import-alias.accept.json`, `litmus-packages/logical-unfolding/child-other-receiver.reject.json`, `litmus-packages/logical-unfolding/child-trait-implementation.accept.json`, `litmus-packages/logical-unfolding/cross-trait-context.accept.json`, `litmus-packages/logical-unfolding/free-caller.reject.json`, `litmus-packages/logical-unfolding/grandchild-implementation.accept.json`, `litmus-packages/logical-unfolding/hidden-helper-access.reject.json`, `litmus-packages/logical-unfolding/inherent-to-trait.accept.json`, `litmus-packages/logical-unfolding/parent-import-alias.reject.json`, `litmus-packages/logical-unfolding/same-context-across-files.accept.json`, `litmus-packages/logical-unfolding/sibling-implementation.reject.json`, `litmus-packages/logical-unfolding/trait-to-inherent.accept.json` |
| `logic.unfold.helpers` | `litmus-packages/logical-unfolding/explicit-free-helper.accept.json`, `litmus-packages/logical-unfolding/free-caller.reject.json`, `litmus-packages/logical-unfolding/free-helper-another-file.accept.json`, `litmus-packages/logical-unfolding/free-helper-child-module.accept.json`, `litmus-packages/logical-unfolding/free-helper-import-alias.reject.json`, `litmus-packages/logical-unfolding/free-helper-parent-module.reject.json`, `litmus-packages/logical-unfolding/free-helper-sibling-module.reject.json`, `litmus-packages/logical-unfolding/hidden-helper-access.reject.json`, `litmus-packages/logical-unfolding/hidden-helper-equation.accept.json`, `litmus-packages/logical-unfolding/nested-explicit.accept.json`, `litmus-packages/logical-unfolding/nested-one-layer.reject.json` |
| `logic.unfold.privacy` | `litmus-packages/logical-unfolding/direct-private-field-control.accept.json`, `litmus-packages/logical-unfolding/free-helper-another-file.accept.json`, `litmus-packages/logical-unfolding/hidden-helper-equation.accept.json`, `litmus-packages/logical-unfolding/private-field-other-file.reject.json`, `litmus-packages/logical-unfolding/private-member.reject.json` |
| `logic.unfold.defaults` | `litmus-packages/logical-unfolding/abstract-default.reject.json`, `litmus-packages/logical-unfolding/inherited-default.reject.json`, `litmus-packages/logical-unfolding/supplied-override.accept.json`, `litmus-packages/logical-unfolding/wrapper-keeps-default-opaque.reject.json` |
| `logic.unfold.generic` | `litmus-packages/logical-unfolding/bound-only-dispatch.reject.json`, `litmus-packages/logical-unfolding/generic-receiver.accept.json`, `litmus-packages/logical-unfolding/same-constructor-distinct-applications.reject.json` |
| `logic.unfold.application` | `litmus-packages/logical-unfolding/call-obligation.reject.json`, `litmus-packages/logical-unfolding/different-application.reject.json`, `litmus-packages/logical-unfolding/explicit-free-helper.accept.json`, `litmus-packages/logical-unfolding/inherent-to-trait.accept.json`, `litmus-packages/logical-unfolding/nested-explicit.accept.json`, `litmus-packages/logical-unfolding/nested-one-layer.reject.json`, `litmus-packages/logical-unfolding/new-capture.reject.json`, `litmus-packages/logical-unfolding/no-implicit-opening.reject.json`, `litmus-packages/logical-unfolding/same-constructor-distinct-applications.reject.json`, `litmus-packages/logical-unfolding/wrapper-keeps-default-opaque.reject.json`, `litmus-packages/logical-unfolding/equation-value.accept.json`, `litmus-packages/logical-unfolding/equation-not-truth.reject.json`, `litmus-packages/logical-unfolding/equation-inline-rewrite.accept.json`, `litmus-packages/logical-unfolding/equation-prop-rewrite.accept.json` |
| `logic.unfold.scope` | `litmus-packages/logical-unfolding/different-application.reject.json`, `litmus-packages/logical-unfolding/inherent-to-trait.accept.json`, `litmus-packages/logical-unfolding/new-capture.reject.json`, `litmus-packages/logical-unfolding/opening-does-not-escape.reject.json`, `litmus-packages/logical-unfolding/proof-leaves-block.accept.json`, `litmus-packages/logical-unfolding/equation-value.accept.json`, `litmus-packages/logical-unfolding/equation-opens-application.accept.json`, `litmus-packages/logical-unfolding/equation-leaves-block.accept.json`, `litmus-packages/logical-unfolding/equation-inline-rewrite.accept.json`, `litmus-packages/logical-unfolding/equation-prop-rewrite.accept.json`, `litmus-packages/logical-unfolding/equation-fold.accept.json`, `litmus-packages/logical-unfolding/equation-substitution.accept.json`, `litmus-packages/logical-unfolding/equation-compose.accept.json` |
| `logic.unfold.checked` | `litmus-packages/logical-unfolding/call-obligation.reject.json`, `litmus-packages/logical-unfolding/changed-opened-body.reject.json`, `litmus-packages/logical-unfolding/checked-definition.accept.json`, `litmus-packages/logical-unfolding/runtime-body.reject.json`, `litmus-packages/logical-unfolding/self-evidence-cycle.reject.json` |
| `logic.unfold.dependencies` | `litmus-packages/logical-unfolding/changed-opened-body.reject.json`, `litmus-packages/logical-unfolding/checked-definition.accept.json`, `litmus-packages/logical-unfolding/child-implementation.accept.json`, `litmus-packages/logical-unfolding/same-context-across-files.accept.json` |
| `logic.unfold.diagnostic` | `litmus-packages/logical-unfolding/another-module.reject.json`, `litmus-packages/logical-unfolding/another-type.reject.json`, `litmus-packages/logical-unfolding/inherent-to-trait.accept.json` |

The exact proposed rules are in `spec/22-logical-unfolding.md`. Revisions to
existing rule identifiers are marked RFC 0008 in chapters 5, 7 and 16; the
accepted versions remain those on the accepted branch until owner acceptance.
The unchanged `mod.signature` rule continues to forbid cross-package body
checking. Unchanged `logic.eq.use`/`logic.rewrite` still govern general equality.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Context identity uses source declarations, not models or layouts; ordinary application selection/coherence first |
| Contracts, logic and proofs | Ordinary explicit equality proof; exact G2 public signatures retained; runtime contracts are partial correctness, not termination |
| Ownership and permissions | Pure logic only; no permission creation or duplication; captures respect mutation versions |
| Erasure and runtime behavior | Expressions and proof certificates erase; dev dictionaries/release specialization unchanged |
| Modules, compilation and caching | Ancestor bodies may be opened in descendant contexts; explicit body dependencies; ordinary clients use signatures |
| C interoperability | No changed ABI or runtime instruction |
| Diagnostics | Unauthorized access diagnosed at unfold, separately from inability to prove a proposition |
| Trust model and Lean model | No new assumptions; independently check opening equations and preserve opacity/identity through admission and sealing |

## Alternatives

| Boundary | Benefit | Cost |
|---|---|---|
| One impl block | Smallest dependency set | Cannot share inherent helpers and trait proofs or split implementations naturally |
| Type constructor × file | Small eligible scope | Physical layout controls proof authority; does not align with module organization |
| Type constructor × module, exact only | Shared same-module implementation context | Splitting proofs into child modules loses authority |
| Type constructor × defining module and descendants (recommended) | Follows logical module organization while keeping directional authority | Explicit body dependencies can reach descendants |
| Whole module | Simple module boundary | Unrelated free callers/types gain access and wider dependencies |
| Whole package/type | Easy sharing across modules | Weakens encapsulation and makes more proofs depend on bodies |

Automatically unfolding eligible bodies is shorter but hides dependencies and
access errors. A whole-function reveal also affects every application, while
a proof-producing per-application expression makes dependencies visible.
A statement that also installs a rewrite is shorter, but duplicates the existing
rewrite mechanism and obscures the distinction between obtaining and using a
fact. The owner selected the expression-only form. A bare `unfold call` or
`unfold(call)` could express the same semantics; `unfold!(call)` makes the
compiler-mediated body access distinct from an ordinary library call.

Selected inherited-default unfolding is logically possible with correctly
bound overrides, but adds access to body templates across file/package
boundaries. This proposal keeps them opaque to preserve signature-only reuse.
A library-only helper cannot itself authorize access to a hidden definition;
checked exported equations remain the ordinary alternative for clients.

## Prior art

Lean distinguishes computation through definitions from rewriting using
propositional equalities; Proverb already adopts a Lean-style kernel and explicit
rewrite terms. This RFC adds its own source visibility/context policy rather
than claiming Lean uses these boundaries. Rust's inherent/trait distinction
informs lookup and placement, not logical body visibility (Rust has no such
proof layer). No external compatibility claim determines this proposal.

## Unresolved questions

The owner selected downward-only module ancestry and authorized implementation
assuming #65 will be accepted, then selected proof-producing `unfold!`
expressions on 2026-12-03. The body-context policy is unchanged by this revision.
The choice and its rationale are recorded in
`issues/unfold-proof-result.md` and the original issue's append-only log.
No parent/sibling permission, inherited-default transparency or whole-function
reveal is introduced. Keep #65 before #59 in the merge order; #44 precedes both.

PR #57's proposed defining-module-only unfolding overlaps this descendant
policy. Integrate the owner's current decisions without adopting unrelated
parts of #57/#60. Source fixtures use the base's virtual package/directory
input; they do not settle Rust-like loading syntax. Cross-crate identity and
re-export coverage awaits that input model. Current alias cases do not claim
those features. Chapter 22 avoids the parallel chapter 19–21 allocations.

The implementation must check equations with the ordinary Rust and Lean kernels,
including equality of Prop-valued calls, without a new axiom. Source coverage
must exercise direct rewrite operands, stored/returned equations, reversal,
substitution and composition; negative controls must reject an unused equation
as implicit transparency, a wrong application and an unavailable body. Extend
both generic profiles/backends and prove generic max. An equation is erased;
no runtime body call or dictionary slot is permitted. Measure affected stages.

A two-build incremental test must change an opened body without changing its
signature, reject stale evidence and preserve unaffected signature-only clients.
The static changed-body case checks an obligation, not cache invalidation.
Metadata validation, parsing, differential agreement and kernel rechecking are
not semantic execution of every paper fixture or a source-preservation proof.

This revision updates the proposed statement-form cases to expression plus
ordinary rewrite form under the owner's explicit request. Their prior semantic
boundaries are retained; new cases separate equation production, lifetime and
explicit use. No compiler/model files belong to this design commit. The new
syntax is marked pending until the separate build implements it. Validation
and independent review results are appended to the decision log and PR.
