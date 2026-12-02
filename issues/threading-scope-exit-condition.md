# Scoped retirement and the Scope exit contract

- **Kind:** decision
- **Status:** open
- **Blocks:** Choosing a closure scope or a state-dependent using exit for scoped work
- **Rules:** `ops.using`, `ops.using.token`, `ops.using.key`, `core.check.enter.token`, `life.rules`, `logic.fn.opaque`, `logic.hole`, `fn.closure.move.needs`, `types.struct.dependent`, `values.drop.discharges`

## Question

Should the first scoped-thread API use a synchronous closure scope, or add
an authoritative count and state-dependent exit predicate to Scope?
Both must end borrowed access before the lender returns. Terminating the
children and retaining their results are separate duties.

## Options

1. Add a token-snapshot predicate to Scope and prove it at every generated
   exit. The root is pinned; mint/return updates it through &mut borrows.
   This supports enclosing-function return/? but adds count conservation,
   cross-file proof/opacity handling, and lowering work. It does not by
   itself prove child termination.
2. A synchronous closure scope borrows N for the call and runs children
   needing &N. Recommend this first, with no Scope change. An admitted
   runtime contract closes registration and waits for the body, every child
   registered through the scope, and their cleanup/in-flight use to finish.
   Tracking is independent of where Join handles move. return/? leave the
   closure. The primitive and concurrent use of shared borrows need admission.

## Closure handles and results

An owned Join handle may leave the closure; its child is already terminated
when scope returns, and a later join collects the retained result. Completion
storage must outlive the scope's bookkeeping, and the handle must grant no
post-exit access to borrowed N or closed scope state. Ordinary & values
cannot be stored in results; first-class references obey their existing
lifetime authority. A blanket handle-confinement theorem is unnecessary.
The scope contract must also cover registration races and descendants
registered through the same scope before ending borrowed use.

## Why bare branded shares are not an option

Under the rules as written, a dependent package can store key as a field
and Share<key> in a later field while its outer type omits key.
types.struct.dependent permits this construction; ops.using.key's visible-
type restriction does not reject the package. core.check.enter.token still
forbids packing the pinned token itself. For an ordinary lifetime scope,
exit consumes Alive and any escaped Ref is inert.

Thus key branding plus !Discard does not prove that every share returns.
The previous option 3 needs an additional escape discipline covering
packaging and calls, or an independent restoration/lifetime mechanism. It
is not a current solution and is removed from the first-slice alternatives.
No new confined class, global packaging ban, or change to accepted Scope
semantics is proposed here. Count-based exit and closure completion do not
need such a ban.

## Evidence and required cases

The [hidden-key probes](../design/threading-confinement/README.md) record the
paper reading separately from executable validation. A nongeneric hidden-
reference case and the decided visible-key rejection both reach the same
source-pipeline limitation: typecheck does not enforce these scope rules,
and full checking cannot elaborate the relevant programs. P0300 is not an
ownership verdict. The core checker already has pinned-token checks, but
these source cases do not reach them. No decided fixture is changed.

For the closure scope, test an escaped completed handle collected later,
a child still running when the body returns, registration/exit races,
startup failure, and references lacking post-scope lifetime authority.
For option 1, test missing/hidden shares, nested scopes, loops, early
return/?/break/continue, and cross-file exit evidence. An implementation
cannot strengthen today's token-only Scope::exit contract. Coordinate the
extension with [using PR #35](https://github.com/nikhilgarg28/proverb/pull/35).

## Log

### 2026-12-01, threading proposal

Separated the pinned-root mechanism already in the core from the missing
generic exit precondition. No Scope rule or implementation is changed.

### 2026-12-01, threading review

Added the borrowed-Needs closure and branded-share alternatives, corrected
the blanket claim that closure scopes require lifetime splitting, and
recorded the cross-file opacity, diagnostics, and nonescape obligations.

### 2026-12-02, scope and library simplification review

Made the common retirement requirement explicit and added the hidden-key
boundary to the same decision instead of inventing separate core mechanisms.
Recorded why pinned-token rejection, key spelling, and Discard alone do not
prove it, and why lifetime confinement does not establish execution affinity.

### 2026-12-02, hidden-key probes

Added the dependent-field return probe and owned/pinned-token controls.
Recorded actual parser/type-only passes and full-check P0300 limitations;
no claim that a missing core-stage implementation rejects hidden escape.
The study now contains the former RFC's common restoration discussion.

### 2026-12-02, first-slice review

Recorded that hidden-key packaging is permitted by the written rules; the
compiler result remains unavailable. Removed branded shares as a standalone
current alternative. Closure scope completion is independent of handle
confinement; completed result handles may escape under owned storage and
ordinary lifetime contracts. No owner decision on options 1/2 is recorded.
