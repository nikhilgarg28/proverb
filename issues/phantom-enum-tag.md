# When can an enum lose its tag?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [Owner decision](../design/decisions/phantom-enum-tag.md)
- **Rules:** `types.class.phantom`, `erase.phantom`, `types.enum`, `mach.value.size`

## Question

Should a runtime enum without an explicit representation be allowed to
derive `Phantom` exactly when it has at most one variant and every payload
field is `Phantom`? If it does, it would take zero bytes and have alignment
one. This leaves logical enums under the existing logical-type rule.

## Evidence

Consider `#[derive(Phantom)] enum Seal { Only }` and
`#[derive(Phantom)] enum Bit { Off, On }`. Both pass the necessary field
test in [chapter 80](../spec/80-proposed-permissions-as-structs.md).
The first needs no information to identify the variant. For the second,
a runtime match that returns 0 for Off and 1 for On cannot be computed
from identical empty representations.

[Chapter 2](../spec/02-types.md) gives runtime enums a stored tag.
[Chapter 82](../spec/82-proposed-machine-model.md) says that a Phantom
type has no bytes, and that an enum with no payload bytes has a u32 tag.
Its special case for a pointer payload cannot settle either example.
[P0264](../diagnostics/P0264.md) and [the provisional decision](../design/decisions/permission-seal-covers-module-tree.md)
use the at-most-one-variant test. That decision was made by an agent.

## Options

- Confirm that test. State explicitly that the layout rule for a Phantom
  type takes precedence over the runtime enum tag rule. Keep ordinary
  unmarked enums under their existing layout. I recommend this reading.
- Keep a stored tag on every such runtime enum and reject both derives.
  This would restrict the enum provision of RFC 0080.

This blocks the exact set of admissible runtime enum derives and their
layout. The proof of the payload check and the erasure of already classified
values are independent of that choice.

## Log

### 2026-12-29, checking representation and function erasure for PR #933

The Lean model proves that a tag test distinguishing two cases cannot
factor through one representation. Neither example has been added as
a decided program.

### 2026-12-29, owner decision in the grounding thread

The owner allows a runtime enum with zero or one variant to derive the
marker if all fields qualify and it has no explicit representation. The
tag is omitted. [RFC 0186](../design/rfcs/0186-phantom-enums.md) records the decision.
