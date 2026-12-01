# A state-dependent precondition for Scope exit

- **Kind:** decision
- **Status:** open
- **Blocks:** using-based scoped thread sharing with outstanding-share accounting
- **Rules:** `ops.using`, `ops.using.token`, `core.check.enter.token`, `life.rules`

## Question

Should Scope expose an associated logic predicate that every generated exit
must establish for its token's current state? The threading proposal needs
a pinned authoritative root with movable shares; retirement is permitted
only when all required shares have returned.

The existing token may be borrowed by &mut, but cannot be passed by value
to a split helper, stored in an entry, or consumed by anything except the
matching exit. Share mint/return must update the root through a borrow.

The present interface requires Token<k> alone at exit. An implementation
cannot strengthen it with an additional zero-count requirement. See the
contract sketch in [threading](../design/threading.md).

## Options

1. Add a predicate over the token snapshot to Scope and require its proof
   at each generated exit. Existing scopes explicitly implement true.
   Recommend this to preserve enclosing-function return/? behavior.
2. Offer closure-based scopes that receive owned authority and return it
   whole. This avoids the Scope interface change, but return/? leave the
   closure and any new lifetime-splitting rule still needs admission.

Default interface method bodies are not a prerequisite for option 1.
Specify interface recognition, call elaboration, and core checks rather
than declaring this change implementation-free.

## Required examples

Show one returned share, one missing share, early return/?, nested scopes,
and a temporary ownership cycle broken before exit. Existing decided
pinned-token tests must retain their verdicts. A zero access count is not
evidence of worker termination: Join still carries completion obligations.

The counted resource needs a lifetime interpretation linking a live share
to the validity of the corresponding borrow. It grants no arbitrary memory
permission. The exit predicate must cover any other restoration obligations.

## Log

### 2026-12-01, threading proposal

Separated the pinned-root mechanism already in the core from the missing
generic exit precondition. No Scope rule or implementation is changed.
