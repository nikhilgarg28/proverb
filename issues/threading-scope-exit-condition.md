# Scoped retirement, hidden keys, and the Scope exit contract

- **Kind:** decision
- **Status:** open
- **Blocks:** a common nonescape/restoration contract for scoped work, inline sharing, and local schedulers
- **Rules:** `ops.using`, `ops.using.token`, `ops.using.key`, `core.check.enter.token`, `life.rules`, `logic.fn.opaque`, `logic.hole`, `fn.closure.move.needs`, `types.struct.dependent`, `values.drop.discharges`

## Question

Should scoped work use a closure-held borrow, key-branded linear shares,
or an authoritative share count with a state-dependent Scope exit predicate?
The common property is restoration/retirement of all issued authority before
the owner or lending hold ends. An exit predicate is one witness, not a
prerequisite for every form of scoped threads, inline mutexes, or schedulers.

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

## Common nonescape argument

ops.using.key covers visible key escape, and core.check.enter.token forbids
packing the pinned token. A movable fragment is not that pinned token. Test
whether a dependent package with fields key: Lifetime and share: Share<key>
can leave a scope without its outer type visibly mentioning the local key.
No accepted/rejected verdict for that case is claimed; the existing pinned-
token rejection does not decide it. Cover opaque wrappers, invariants,
foreign storage, and leak paths, including Discard wrappers with linear
fields whose Drop must run. Moving a share into an inaccessible owner is not
restoring it to the lender. A theorem must cover reachable holdings, not
only source spelling or ordinary unused-variable checks.

If a scoped share scheme establishes this full argument, reuse it across
scoped threads, inline mutex holds, and local scheduler restoration. Until
then their contract must specify how real authority comes back; with_mutex
is not an implicit trusted answer. A count/exit predicate is an alternative
witness and must be justified by conservation. Preserve ordinary owned
packages and established pinned-token verdicts.

Scope confinement does not imply execution confinement: visiting a child
thread and returning before exit can satisfy nonescape. Nor does return of
borrowed data imply OS-thread termination. Resume-owner conditions and Join
completion remain separate even if all three uses share one retirement lemma.

## Concrete hidden-key probes

[Three open source probes](../design/threading-confinement/README.md) compare
ordinary owned packing/unpacking, returning a linear Inside wrapper whose
key is stored in a field, and packing the pinned token itself. Packed<S>
has no index for the fresh scope key; Share<S>(key) inside it does. This is
not the existing Stash<k> example with k in the outer type.

All three parse and pass name/type-only checking at compiler/model 9c54b96.
All full checks stop at P0300 for unsupported generic elaboration, including
the pinned-token negative control. There is no ownership verdict yet.
Inside may be an inert reference; this probe introduces no trusted liveness
share, and an accepted hidden package alone would not prove unsafe access.
A concrete share-mint/retire interpretation is still required for that test.
The common restoration obligation may also be witnessed by complete
ownership return or count conservation; this particular theorem does not
gate every possible encoding.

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
