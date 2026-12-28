# Which foreign entries receive roots?

- **Kind:** decision
- **Status:** open
- **Rules:** `fn.entry.roots`, `trust.abi.definition`, `perm.root`, `perm.root.duplicate`

## Question

Should the example for a defined extern follow RFC 0134's grant of a new
root by value at each foreign call? What does the caller have to hold?

## Evidence

The [decided example](../litmus-packages/fn-entry/extern-cannot-request-root.reject.json)
rejects `pub extern fn decode(x: u32) -> u32 needs(Abort) { x }` because
a defined extern cannot list needs. [RFC 0003](fungible-contracts.md)
left this to `trust.abi.definition`. The [accepted amendment in chapter 134](../spec/134-proposed-threads.md#existing-rules-this-chapter-would-revise)
permits taking a root by value, a new one at each call. The signature
takes the root by value and otherwise uses only plain integers.

The [trust table](../design/TRUST.md) still says that only the launcher
and test harness create roots and that external callers hold the listed
rights. That also predates `duplicate` and the [simulator's grant](../spec/151-proposed-runtimes-and-io.md).
The caller's authority to invoke an export and the callee's new instance
of a root are distinct obligations. A Proverb call to an entry still
has to pass its arguments normally.

## Options

- Keep the foreign caller's responsibility for the listed authority.
  Let the trusted boundary provide a fresh instance at each foreign
  invocation. I recommend this reading. Make the by-value example
  positive, keep a rejection for a borrowed root, and update the trust
  table to name the separate grants and duplication.
- Let a foreign invocation itself grant authority with no caller
  assumption. This would change the trust claim for exports.
- Retain the old ban on roots and revise RFC 0134 explicitly.

The answer affects the formal admission of exported functions and the
origin of their roots. It does not affect which receiver a call to
`duplicate` requires. No decided fixture has changed.

## Log

### 2026-12-28, checking root sources for PR #933

Found while comparing the entry and ABI rules with RFC 0134 and the
existing example. The separate [provisional note about access to
`start`](../design/decisions/std-start-builds-the-roots.md) describes
an implementation concern. It does not authorize an ordinary client
to manufacture a root.
