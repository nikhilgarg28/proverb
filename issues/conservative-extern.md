# Conservative extern definitions

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's instruction in the erasure conversation on 2026-11-30
- **Blocks:** checked foreign entries and erasure
- **Rules:** `trust.abi.definition`, `trust.abi.values`, `trust.abi.checks`, `trust.abi.callback`, `trust.abi.export`, `core.check.foreign`

## Decision

Apply the conservative signature rule to every defined extern function,
including private callbacks. Only unrestricted `pub extern fn` is exported
by name. Reject unsupported caller obligations rather than synthesizing
runtime checks. The accepted record is
[conservative-extern](../design/conservative-extern.md).

## Log

### 2026-11-30, owner conversation about erasure

The owner approved `pub extern fn` as the named export marker, a
conservative signature rule including nested logical fields and implicit
ownership obligations, application to all defined extern functions, and
no automatic runtime checks. The owner requested a separate specification
PR followed by an update to build PR #17. The owner also asked about types:
foreign headers expose required value layouts; source visibility is not
a binary type symbol.
