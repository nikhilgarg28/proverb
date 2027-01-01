# Owner decisions for the Chapter 13 migration

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner review of decisions 1–12 on 2026-12-15 for PR #242
- **Blocks:** selecting the intended verdicts and diagnostics for the legacy retirement suite
- **Rules:** `types.logical.model`, `trust.import.check`, `core.check.join`, `ops.loop.gives`, `gen.std.logical`, `mod.prelude`

## Question

Which rules should the replacement compiler enforce where earlier decisions,
examples and implementations disagree? These are the owner's final choices
from this review. The [migration ledger](chapter13-migration-expectations.md)
records observed behavior, including earlier provisional judgments. These
decisions supersede conflicting judgments. Implementation and verification
remain tracked in the [retirement log](retire-pre-chapter13.md).

## Decisions

### 1. Boolean conditions in logical functions

Require a boolean condition. A proposition such as `n === 0` needs an explicit
source-visible operation that computes a boolean for that proposition.
Keep boolean elimination separate from deciding a proposition. Defer general
user-defined decidability. Migrate affected library definitions, including
powers, bit operations, list indexing and range steps. Reject the implicit
conversion in 026921 and retain a working explicit version.

### 2. Generic defaults on functions

Keep defaults for runtime and logical functions. Explicit arguments win.
When the argument list is omitted, infer what the call determines and fill
remaining defaulted parameters afterward. Preserve the existing rules for
explicit partial lists and validate bounds. Resolve all defaults in the
frontend. This supersedes the initial preference for defaults before inference.

### 3. Constructed receivers and termination

Keep Chapter 13 witness selection. Accept 471c47 when the wrapper supplies
a terminating override. Reject cycles through the same receiver and through
successively larger wrappers. Cover mutual recursion across traits and
explain the relevant call chain. Avoid enumerating concrete instantiations.

### 4. Models in logical signatures

Write `ModelOf<T>` for a runtime type parameter in a logical signature.
Reject bare runtime `T` there even with `T: Copy` (5ec2aa). Logical types
such as `T: Logical` can appear directly. Every runtime value can be observed
in logic through its model without any additional bound, including `Copy`.
Preserve explicitly declared bounds and the usage rules of logical values.
Observing a permission grants no authority. Keep ordinary contract references
to runtime values as observations of their models.

### 5. Foreign declarations

Require target-specific C header validation during `proverb check`.
Check prototypes, layouts and constants even for trusted imports.
Keep verification of callers against the declared contract separate from
this validation. Resolve executable bindings when building or linking.
Split ded4b4 into missing header, incompatible header, valid header without
a binding, and a fully bound executable control.

### 6. Common facts at ordinary joins

Preserve facts shared by every incoming edge after substituting result
binders and accounting for current place versions. Start with structural
equality over facts expressible in the continuation. Avoid proof search
for equivalent or weaker propositions. Users can establish the same fact
explicitly on each branch. Keep permissions subject to linear ownership.
Retain per-edge checking of written postconditions. In 58167b and 787ff3
an independent proof of the shared fact after the join should also succeed.
The implementation plan is to discover the intersection during elaboration
and supply explicit evidence to existing Core join parameters.

### 7. Structurally unreachable code

Reject unreachable statements uniformly in runtime, logical and proof code.
Include unconditional terminators, diverging expressions and exhaustive
branches that all terminate. Base reachability on control flow. Constant
folding and proof automation must not change source legality. Diagnose the
unreachable statement and point to the terminator where possible.

### 8. Explicit model equivalence

Require an explicit model relation for both handwritten and derived
`PartialEq`. Use `#[model(derive(PartialEquiv))]` or a written relation.
Keep the analogous `Eq` and `Equiv` obligations. Check each generated
implementation normally. Align the constructor-facts example's declaration
and implementation bounds as well as supplying the model relation.
Report missing evidence at the source derive.

### 9. Borrowed patterns

Use ordinary place syntax for borrowed bindings, including pattern bindings.
For a borrowed slice of integers write `[x, ..] => x`. Reserve `*` for
actual dereference. Preserve the access mode and reject moves out of a shared
borrow. Track separate slice and ownership gaps independently.

### 10. Explicit pow2 import

Keep the source prelude unchanged. Use `use std::logical::pow2;` in examples
that require the name. Keep arithmetic reasoning independent of source imports.
Check package roots separately and ensure negative examples reach their
intended proof obligation.

### 11. Loop exits

Use decision 6 on outgoing loop edges if it shares the same machinery at
reasonable development and compilation cost. Include the normal exit and
each break targeting this loop. A lone normal exit can therefore export
its negated condition. Keep loop-local names scoped. Require written
`gives` on every exit when supplied. Keep iteration invariants explicit.

If sharing is costly, retain the December 9 rule requiring explicit
`gives` to export exit facts. Record the reason and measurements where
available. Never introduce a special case for breakless loops. Align Chapter 5,
Chapter 40 and both conflicting examples with the selected implementation.

### 12. Expansion and diagnostics

Separate derive expansion from resolution where practical. Keep isolated
token templates selected by language item until library macros can replace
them. Defer the full macro system. Keep source origins alongside semantic
representations, including generated declarations. Before legacy deletion,
require source diagnostics for expected rejections, including meaningful
locations and codes. Hide generated names and internal rule labels. Preserve
the distinction between invalid input, unsupported constructs and compiler
bugs. Connect proof failures to obligations and failing operations when
available. Full IDE integration and automated fixes can follow later.

## Log

### 2026-12-15, PR #242

The owner confirmed these decisions and requested implementation during M1.
Keep frozen inputs intact and report migrated examples separately. Add a
regression test for every uncovered bug. Jitter and incremental work remain
paused through legacy retirement.

### 2026-12-28, macro work resumes

The [new direction](../design/decisions/resume-full-macros.md) lifts the
deferral in decision 12. The generator transition and source diagnostics
still apply. See [the refresh questions](macro-refresh.md).
