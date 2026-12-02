# Authority for unscoped cyclic ownership

- **Kind:** decision
- **Status:** open
- **Blocks:** Construction and abandonment of leak-permitting Rc and Arc
- **Rules:** `mem.alloc.guarantees`, `perm.value`, `core.check.enter.token`

## Question

Should entering leak-permitting shared ownership require explicit authority,
and what authority permits abandoning a nonempty access ledger?

## Options

1. Require &AllowLeak at ownership-mode entry and explicit consuming
   abandonment. Recommended direction. Its source must be specified:
   entry-granted authority or a documented relationship to the allocator;
   the threading API must not mint it freely.
2. Permit these leaks as part of ordinary allocation authority. Simpler
   signatures, but callers lose a separate guarantee about retained storage.
3. Offer only mandatory-retirement ownership initially. This excludes
   permanently cyclic graphs until a collector or a leak mode is admitted.

## Boundaries

Normal Access retirement requires actual ledger emptiness. Authorization
at construction does not make every Access discardable. The payload
restriction is a [separate decision](threading-leak-payloads.md).
No option authorizes freeing accessible borrowed memory or laundering a
pinned scope root. Test both explicit abandonment and normal retirement.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.
