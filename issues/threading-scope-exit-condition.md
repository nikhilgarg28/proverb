# Scoped-thread retirement and the Scope exit contract

- **Kind:** decision
- **Status:** open
- **Blocks:** using-based scoped thread sharing with outstanding-share accounting
- **Rules:** `ops.using`, `ops.using.token`, `ops.using.key`, `core.check.enter.token`, `life.rules`, `logic.fn.opaque`, `logic.hole`, `fn.closure.move.needs`

## Question

Should scoped work use a closure-held borrow, key-branded linear shares,
or an authoritative share count with a state-dependent Scope exit predicate?
An exit predicate is not a prerequisite for every form of scoped threads.

The existing token may be borrowed by &mut, but cannot be passed by value
to a split helper, stored in an entry, or consumed by anything except the
matching exit. Share mint/return must update the root through a borrow.

The present interface requires Token<k> alone at exit. An implementation
cannot strengthen it with an additional zero-count requirement. See the
contract sketch in [threading](../design/threading.md).

## Options

1. Add a predicate over the token snapshot to Scope and require its proof
   at each generated exit. Existing scopes explicitly implement true.
   This preserves enclosing-function return/? behavior and blocks exit
   when shares are hidden, but adds proof/elaboration work and count invariants.
2. A synchronous closure scope holds &N across the entire call and admits
   scoped jobs with needs(&N), using fn.closure.move.needs. Its primitive
   protocol must finish every child/access and restore results before
   returning, including errors. No fractional Alive rule is inherently
   required by this option. Recommend investigating it first; return/?
   leave the closure. Child handles and results still need confinement.
3. Key-branded !Discard shares without an exit predicate. This is sufficient
   only with a complete nonescape argument covering existential packaging,
   invariant/foreign storage, and leaks. A visible key in a type and a ban
   on discarding it do not alone settle those hidden paths.

Default interface method bodies are not a prerequisite for option 1.
Specify interface recognition, call elaboration, and core checks rather
than declaring this change implementation-free.

For option 1, a cross-file generated exit cannot simply unfold can_exit's
opaque body, and a hole does not call a lemma. Specify an evidence channel
or a narrow reduction rule for known implementations. Test from a different
module. Coordinate with [using PR #35](https://github.com/nikhilgarg28/proverb/pull/35):
its token-only exits can land first; this extension changes their call
contract afterward. Do not silently change logic-function opacity globally.

## Required examples

Show one returned share, one missing share, early return/?, nested scopes,
and a temporary ownership cycle broken before exit. Existing decided
pinned-token tests must retain their verdicts. A zero access count is not
evidence of worker termination: Join still carries completion obligations.

Test count preservation through dynamic spawn/join loops. A failed generated
exit must diagnose the user's return/?/break/continue and the outstanding
obligation, following design/diagnostics.md. Keep unit shares stateless or
put their weight in the type.

The counted resource needs a lifetime interpretation linking a live share
to the validity of the corresponding borrow. It grants no arbitrary memory
permission. The exit predicate must cover any other restoration obligations.

## Log

### 2026-12-01, threading proposal

Separated the pinned-root mechanism already in the core from the missing
generic exit precondition. No Scope rule or implementation is changed.

### 2026-12-01, threading review

Added the borrowed-Needs closure and branded-share alternatives, corrected
the blanket claim that closure scopes require lifetime splitting, and
recorded the cross-file opacity, diagnostics, and nonescape obligations.
