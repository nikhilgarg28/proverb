# Conservative extern definitions

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's instruction in the erasure conversation on 2026-11-30
- **Blocks:** checked foreign entries and erasure
- **Rules:** `trust.abi.definition`, `trust.abi.values`, `trust.abi.type`, `trust.abi.type.export`, `trust.abi.checks`, `trust.abi.callback`, `trust.abi.export`, `core.check.foreign`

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

### 2026-11-30, owner follow-up about exported types

The owner approved explicit type opt-in and standalone publication, then
broadened the annotation from structs to every type declaration, including
enums. Unsupported representations are errors. Every type in a defined
extern function's signature must qualify, recursively. Only extern types
and functions promise the C ABI; ordinary user-defined layouts and calling
conventions are implementation-defined. Arithmetic scalars qualify
intrinsically, and aliases preserve their target's qualification.

### 2026-12-01, owner review of PRs #24 and #17

The owner requested preservation of the nullable-pointer layout guarantee,
core checks limited to function entry obligations, and backend ownership
of publication validation. Linear/logical-field rejection examples now
opt in with extern and fail on the type declaration. Callback examples
must actually pass an address; publication exclusions are exercised by
negative C compilation/linking cases, not by rejecting valid Proverb
visibility declarations. Elisions in defined extern contracts are rejected.
