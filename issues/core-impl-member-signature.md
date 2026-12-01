# How the core checks an implementation's member against its interface

- **Kind:** decision
- **Status:** open
- **Blocks:** implementations whose own contract is stronger than the interface's
- **Rules:** `core.check.interface`, `gen.interface.contract`

## Question

An implementation's member must satisfy the interface's contract
(`gen.interface.contract`). An implementation may say more:
`impl Ord for u32` may give facts that `Ord::cmp` does not promise, and a
caller that knows the type is `u32` may use them. In the core, the
function an implementation names for a member is checked against what?

## Options

- **A.** The member's declaration exactly, with `Self` replaced. Where the
  implementation's own function says more, elaboration writes a function
  with the interface's signature that calls it, and names that one in the
  implementation. Calls on a known type call the implementation's own
  function directly. The core needs no check of one contract against
  another.
- **B.** The named function's own signature, with the core checking that
  it refines the member's: its `needs` follow from the member's, and the
  member's `gives` from its. Each implication is a proof term elaboration
  supplies. No extra function, but the core gains a refinement check.

## Least committal choice

`core.check.interface` states A, which needs nothing new of the core. B
can replace it without changing what any program means.

## Log

### 2026-12-01, core revision

Raised with [design/core-contents.md](../design/core-contents.md), which
keeps interfaces abstract in the core.
