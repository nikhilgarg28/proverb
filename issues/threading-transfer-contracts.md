# Operation contracts or structural thread-transfer classes

- **Kind:** decision
- **Status:** open
- **Blocks:** The concurrent interpretation of ordinary values and shared borrows
- **Rules:** `perm.value`, `perm.fields`, `mem.frac`, `trust.import.state`

## Question

Should thread safety be enforced by operation contracts alone, or by
structural transfer/sharing classes in addition?

## Options

1. Operation contracts, with owner checks or an execution-bound witness for
   truly affine operations. Recommended direction: it supports moving an
   exclusive access group and its handles as a unit.
2. Structural classes restricting transfer and shared access. This requires
   transitive checking through fields, permissions, and hidden resources.

## Obligations

Transferring a value preserves its ownership interpretation; this is not
permission to ignore an operation's owner condition. Shared accesses may
run concurrently when their remaining requirements coexist. Every trusted
operation and foreign binding must satisfy both conditions, including
cleanup, caches, lifetime operations, and returned references. Audit the
rules; absence of a class is not evidence that old imports already comply.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.
