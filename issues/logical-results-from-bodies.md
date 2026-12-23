# Logical results from function bodies

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0077, accepted 2026-12-23
- **Blocks:** `Scope` and `ScopeMut` implemented outside `std`
- **Rules:** `fn.result.logical`, `fn.contract.return`, `core.check.call`, `core.check.return`, `core.check.trait`

## Scope

[RFC 0077](../design/rfcs/0077-logical-results-from-bodies.md) makes a
function's named results one dependent tuple in every function. Until now a
result of an opaque type (`Lifetime`) or of a trait's associated type
(`Self::Key`) was a binder apart from the result, in `std` only.

## Decision

| # | Question | Options | Decided |
|---|---|---|---|
| L1 | May any function have logical results, or only trusted bodyless ones? | (a) any function; (b) trusted bodyless only | (a), owner |
| L2 | How does a body return them? | (a) as the whole tuple, or by ending in a call with the same result; (b) also the value alone, with the keys inferred from its type | (a), agent; (b) can be added later |
| L3 | Which named results are special? | (a) none: every named result is a part of one dependent tuple; (b) results of some key types are binders apart from it | (a), agent |
| L4 | `begin_shared` and `begin_mutable` give `Alive<k>` without saying that it must be consumed while the place is held. How is their key kept from leaving a body? | (a) both are private to `std::lifetime`, where only `enter` of `Lending` and `LendingMut` may return it: a review rule for that module; (b) state the condition in their signatures (lending redesign) | (a), agent |
| L5 | How does an implementation that chooses its own key type match its trait? | (a) its method has the trait's parts in order, at the types it chose; (b) only opaque key types can be chosen | (a), agent |
| L6 | May the key of a `using` block leave the block? | (a) as a part of a dependent tuple, whose type does not name it; (b) never, which needs a rule against functions that repack it | (a), agent |

## Log

- 2026-12-13 02:25Z: owner chose L1 (a), "Yes, any fn (widen it)", in the thread "Bring resolution and type checking up to subset", after the Scope thread's `enter` met the trusted-only rule.
- 2026-12-13: RFC 0077 drafted with a notion of "keys" inferred from the returned value, and reviewed (4 high, 6 medium, 2 low).
- 2026-12-23 02:22Z: owner left the open choices to the agent: "I'd defer to you but I do want this solved well and systematically", asking for `Scope` and `ScopeMut` usable by any user type (thread "Build using blocks and Lend end to end").
- 2026-12-23: L2 to L5 decided as above. RFC 0081, accepted since the first draft, already makes named results a dependent tuple, so the "key" notion was dropped.
- 2026-12-23: a fresh reviewer tried about 75 programs on the build and found no unsound one accepted. L6 states what the review found unsaid.
- 2026-12-23 07:33Z: the owner accepted RFC 0077 on a decision card, L2 to L6 included: `design/decisions/rfc-0077-accepted.md`.
