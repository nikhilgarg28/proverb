# RFC 0198: Authority and fresh roots on foreign entry

- **Status:** accepted
- **Issue:** issues/foreign-entry-root-grant.md
- **Supersedes:** none

## Summary

On 2026-12-29 the owner confirmed both the authority assumption of RFC
0003 and the new instance at each invocation of RFC 0134. The
[trust table](../TRUST.md) names these obligations separately.

## Motivation

`pub extern fn decode(x: u32) -> u32 needs(Abort) { x }` can be called
from outside checked code. A foreign caller must be entitled to the
operation even though no root appears in its C argument list.

## Design

Each foreign invocation of a defined extern, including a callback,
receives a fresh instance of every listed root. The caller must hold
the listed authority. Each root appears at most once and by value.
Changing the example to `needs(&Abort)` is an error. The boundary has
no loan to pass along. A call from checked Proverb code must discharge
ordinary needs and supplies its own arguments.

The thread-specific entries of RFC 0134 are still lent. Neither
`Current<t>` nor `Suspend` is a root. Imported declarations retain
their own restrictions. The simulator's grants and duplication of
existing roots are unchanged.

## Rules

| Rule | Examples |
|---|---|
| `fn.entry.roots` | `litmus-packages/fn-entry/extern-takes-root.accept.json`, `litmus-packages/fn-entry/extern-borrows-root.reject.json` |
| `trust.abi.definition` | `litmus-packages/fn-entry/extern-takes-root.accept.json`, `litmus-packages/fn-entry/extern-borrows-root.reject.json` |

## Reworded rules

| Rule |
|---|
| `trust.abi.callback` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Keep the thread parameter exception. Reject other generic parameters. |
| Contracts, logic and proofs | The foreign authority condition is an assumption. A Proverb caller must supply its entries. |
| Ownership and permissions | Each invocation gets a fresh root by value. |
| Erasure and runtime behavior | A grant contributes no bytes to the prototype. |
| Modules, compilation and caching | Determine the allowed entries from the definition's signature, regardless of visibility. |
| C interoperability | The C caller passes the same runtime arguments as before. |
| Diagnostics | Reject a borrowed root on the declaration. |
| Trust model and Lean model | Model the caller assumption independently of fresh issuance. |

## Alternatives

A blanket ban would undo the by-value grant of RFC 0134. Omitting the
caller assumption would grant authority to any foreign caller.

## Prior art

The launcher and test harness in RFC 0003 already provide roots by
value. The foreign case has its own caller obligation.

## Unresolved questions

None for this decision. The two package examples specify the boundary.
Check freshness across calls and the ordinary-call distinction in Lean
before testing implementation correspondence.
