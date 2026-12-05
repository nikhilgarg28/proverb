# How `std` marks a trusted declaration

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner approval of option A
- **Rules:** `mod.std.trusted`, `mod.std.pending`, `trust.import.contract`

## Question

A function of `std` may be a trusted declaration: no body, and a contract
that is assumed (`mod.std.trusted`). How is one written, so that it is
told apart from a function whose body is still to be written (`{ .. }`,
`mod.std.pending`) and from an ordinary function?

## Options

- **A.** `trusted "reason" fn f(..) ..;`, the form an imported C
  function's contract has (`trust.import.contract`), allowed in `std`
  outside an import block. The reason is reported with the C ones.
- **B.** A declaration that ends in `;` with no body, allowed only in
  `std`. The trust model is the only list of reasons.
- **C.** An attribute, `#[trusted("reason")]`, on an ordinary declaration.

## Least committal choice

None is made in the source. The Lean model of the core and the compiler's
core represent a trusted declaration as a function with no body, which all
three options produce.

## Log

### 2026-12-01, core revision

Raised with [design/core-contents.md](../design/core-contents.md), which
moves the lifetime rules into `std` as trusted declarations.

### 2026-12-04, owner accepts option A

Write a trusted standard-library declaration as
`trusted "reason" fn f(..) ..;`. The declaration has no body. The
reason is recorded with the assumption in the build report. This
settles the spelling. The existing trust model governs the
declarations allowed in `std` and their contracts.
