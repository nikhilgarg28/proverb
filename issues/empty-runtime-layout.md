# Public layout of empty runtime types

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C16 decision in the core-semantics review on 2026-12-01
- **Blocks:** public layout queries and foreign ABI support for empty runtime types
- **Rules:** `types.struct`, `types.tuple`, `trust.layout`, `mem.layout`

## Question

What are the size, alignment and embedding rules for unit and runtime
structs with no runtime fields? Logical fields occupy no space, but
standard C11 has no empty struct. This includes `struct Ticket {}` and a
runtime struct whose fields are all permissions.

Options include a one-byte empty runtime object, zero-sized objects using
a C extension, or omitting empty values from aggregate representations
with a separate rule for taking their addresses. These differ in layout,
portability and the semantics of `size_of` and `align_of`.

M1 uses a one-byte placeholder internally, with the owner's approval.
Core format 0 cannot query layout or declare foreign exports, so this does
not decide a public layout rule. Logical fields remain absent from C.

## Decision

Choose genuine zero-sized runtime values (option B in the review): unit
and empty runtime structs have size zero and alignment one, including
runtime structs whose fields all erase. Empty fields and arrays of empty
elements require no per-value payload bytes. Logical values remain
erased. Do not promote M1's internal one-byte placeholder to the public
layout contract or force it into aggregate storage.

Zero size does not remove ownership obligations. Explicit `!Discard`
values must still be consumed or transferred as decided in C3/C8, and
permission-bearing values retain their distinct holdings. Construction,
destruction and other operations keep any required runtime effects even
when their values have no payload representation.

Lowering must support the choice in C and eventual native code without
requiring a C empty-struct extension or per-value runtime identity
bookkeeping. Omit empty storage components where appropriate and preserve
the language's layout queries. This choice does not independently widen
the accepted foreign-interface eligibility rules.

The remaining cell-identity, address and retyping semantics are a
separate decision in
[zero-sized-cell-identity](zero-sized-cell-identity.md). Size zero alone
does not resolve that question. Reconcile the specification, model and
pipeline through
[core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, M1 owner conversation

The owner approved C11 with one-byte placeholders as an internal
representation, explicitly leaving public layout and ABI open. Resolve
this question before exposing that representation to layout queries or C
callers.

### 2026-12-01, owner, core-semantics review (C16)

The owner chose B, genuine zero size with alignment one, and stated a
general preference for zero-cost abstractions. Imported this issue from
`origin/codex/m1-erasure-lowering`, preserving the original question and
log. Record the layout choice now; defer implementation. The address-based
memory model requires a follow-up decision about distinct zero-sized
cells, recorded separately rather than silently choosing its semantics.
