# The Proverb specification

The specification states the language as rules. Questions that are not
settled, and rules that are provisional, are tracked in `issues/` at the
top of the repository. New proposals follow the [RFC process](../design/rfcs/README.md).
A new rule listed by a draft/proposed RFC is proposed, not implemented or
accepted, even when its text is staged here for review. Proposed sections
are marked prominently. `cargo xtask context` shows RFC provenance and
status. Existing rules retain their authority and existing open issues.

Every new rule and later change to an existing rule is listed in the
responsible RFC's Rules table with boundary examples. Acceptance is an
explicit owner decision. The frozen legacy inventory records rules that
predate numbered RFCs without changing their status.

## Reading order

| Chapter | Subject |
|---|---|
| [01-overview](01-overview.md) | Goals, sorts of things, notation |
| [02-types](02-types.md) | Runtime and logical types, classes of types |
| [03-values-and-places](03-values-and-places.md) | Ownership, modes, places, open and whole, drop |
| [04-functions](04-functions.md) | Functions, contracts, accessors, closures |
| [05-logic](05-logic.md) | The logical layer |
| [06-operations](06-operations.md) | Proof obligations, control flow, loops |
| [07-generics](07-generics.md) | Traits, laws, implementations |
| [08-permissions](08-permissions.md) | Charters, assets, deeds, the deed rules |
| [09-memory](09-memory.md) | Memory deeds and primitives, unions |
| [10-lifetimes](10-lifetimes.md) | The lifetime library and its trusted rules |
| [11-trust-and-c](11-trust-and-c.md) | Trusted declarations, C interop, compilation |
| [12-deferred](12-deferred.md) | What the first version leaves out |
| [13-core](13-core.md) | The core calculus: syntax, checking, run-time semantics, soundness |
| [14-elaboration](14-elaboration.md) | The translation from the surface language to the core |
| [15-text](15-text.md) | Strings, characters, literals, formatting |
| [16-modules](16-modules.md) | Modules, packages, visibility |
| [17-packages](17-packages.md) | Manifests, registry-free packages and crate dependency visibility (RFC 0006) |
| [17-generic-declarations](17-generic-declarations.md) | Accepted generic checking and compilation boundaries (RFC 0007) |
| [18-fungible-contracts](18-proposed-fungible-contracts.md) | Accepted by RFC 0003 — contract determination, fungible permissions, root permissions and proved arithmetic |
| [18-try-blocks](18-try-blocks.md) | Local propagation and the lawful Try protocol (RFC 0002) |
| [19-configuration-and-tests](19-configuration-and-tests.md) | Target layout, cfg and testing (RFC 0006) |
| [20-builtin-forms](20-builtin-forms.md) | Reserved bang syntax and assertion wrappers (RFC 0006) |
| [23-trait-values](23-trait-values.md) | Trait values: `Any`, its constructor and destructuring (RFC 0012, RFC 0053) |
| [25-core-trait-values](25-core-trait-values.md) | Trait values in the core calculus (RFC 0022) |
| [30-surface-grammar](30-proposed-surface-grammar.md) | The surface grammar, words to declarations (RFC 0028) |
| [31-patterns-and-matching](31-proposed-patterns-and-matching.md) | Patterns, exhaustiveness, facts per arm, `if let`, `let .. else`, `while let`, named branches (RFC 0029) |
| [32-using-blocks](32-proposed-using-blocks.md) | `using` blocks and tuples of scopes (RFC 0030) |
| [33-recursive-logical-types](33-proposed-recursive-logical-types.md) | Accepted by RFC 0031 — recursive and nested logical types |
| [35-consuming-arms](35-proposed-consuming-arms.md) | Consuming arms of a by-value `case` (RFC 0034) |
| [36-comparison-chains](36-proposed-comparison-chains.md) | Comparison chains such as `0 <= i < n` (RFC 0035) |
| [37-proof-slots](37-proposed-proof-slots.md) | Accepted by RFC 0036 — proof slots on proved operations, `e by p` |
| [39-logical-matches](39-proposed-logical-matches.md) | `matches!(e, p)` in logic, and named arms with `_`, `..`, ranges or alternatives (RFC 0039) |
| [40-loop-exits](40-proposed-loop-exits.md) | Named loop conditions, a loop's `gives` and `else`, and named iterators in place (RFC 0040) |
| [41-range-loops](41-proposed-range-loops.md) | `a..b` as std's `Range<T>`, the built-in range loop retired, what an iterator keeps across steps, and implementations that restate contracts (RFC 0041) |
| [42-operand-facts](42-proposed-operand-facts.md) | Facts of left operands of `&&`, `||` and `==>`, and naming them with `(h: c)` (RFC 0042) |
| [44-impl-termination](44-proposed-impl-termination.md) | Termination of implementations by their form, no size-change analysis (RFC 0044) |
| [51-module-specs](51-proposed-module-specs.md) | Module specifications (RFC 0051) |
| [52-static-data](52-proposed-static-data.md) | Static data (RFC 0052) |
| [57-trait-value-syntax](57-proposed-trait-value-syntax.md) | How trait values are written: the binder form as a type argument, names in the `Any` pattern (RFC 0057) |
| [60-floats](60-proposed-floats.md) | Floating-point numbers, literals, IEEE model, operations, conversions, core primitives (RFC 0060) |
| [80-permissions-as-structs](80-proposed-permissions-as-structs.md) | Permissions as ordinary structs: sealing, transport by equality, `Phantom`, erased functions, `Remains<T>` (RFC 0080) |
| [81-dependent-tuples](81-proposed-dependent-tuples.md) | Tuple types whose components mention earlier ones: values that carry their own proof (RFC 0081) |

Some accepted chapters retain `proposed` in their paths for stable links.
The RFC records the decision. Acceptance alone says nothing about compiler
support.

## Chapters with open proposals

| Chapter | Subject |
|---|---|
| [22-logical-unfolding](22-logical-unfolding.md) | Proposed explicit proof-body access and implementation contexts (RFC 0008); `unfold!` as a term for a body (RFC 0046, accepted, not built) |
| [82-proposed-machine-model](82-proposed-machine-model.md) | A sequential machine model, Corps, `Place` and `Ptr::via`, the Heap's `Grant` (RFC 0082, proposed) |

## Conventions

**Rules.** A rule has an identifier and one paragraph:

> r[values.modes.unmarked]
> An unmarked parameter takes its argument by value.

Identifiers are stable. Text may be revised; an identifier is never reused
for a different rule.

**Examples.** Code blocks are Proverb unless marked. A block may end with a
verdict comment: `// accept` or `// reject: rule.id`. The `litmus/` directory
holds the same kind of program as separate files.

**What is trusted.** The specification identifies the core
rules (which a kernel checks against), the trusted rule sets of chapters 8
to 10 (each a short list, stated in full), and trusted C declarations and explicit assumptions admitted in
checked trusted bodies (chapter 11). Everything else is derived and checked.

## Structure of the definition

The surface language of these chapters is defined by elaboration into a
small core calculus. Only the core, the trusted rule sets, trusted C declarations and
admitted source assumptions are trusted. A model of the core as an executable interpreter
is the reference against which the litmus corpus is run.
