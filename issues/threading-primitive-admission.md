# Assume synchronization contracts first or derive them first

- **Kind:** decision
- **Status:** open
- **Blocks:** Whether initial locks and counted ownership depend on generic invariants
- **Rules:** `mod.std.trusted`, `trust.base`

## Question

May the first Mutex, RwLock, Arc, and keyed-cell operations be separately
assumed contracts, or must they first be derived from generic invariants?

## Options

1. Admit narrow contracts as Assumed, each with a trust-inventory entry,
   tests, and a named discharge obligation. Recommended implementation path;
   it follows the existing distinction between assumed and proved primitives.
2. Derive all these operations before exposing them. Smaller initial trusted
   library surface, but blocks shared mutation on the invariant semantics.
3. Admit only owned transfer and read fractions first. Useful without either
   locks or a ledger; continue synchronization research independently.

## Acceptance

The [threading record](../design/threading.md) lists candidate boundaries.
An acceptance record must enumerate exact signatures and failure/cleanup
contracts; a count such as 'ten assumptions' is not a trust inventory.
No assumption is added in this PR. A keyed-cell assumption cannot be presented
as an ordinary checked permission ledger. Runtime tests do not discharge its
semantic obligation.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.
