# Who may prove a change of representation?

- **Kind:** decision
- **Status:** open
- **Blocks:** a user proof route for representation changes and a shared justification for the RFC 0111 APIs
- **Rules:** `reprchange.image`, `reprchange.parts`, `reprchange.authority`, `reprchange.borrow`, `reprchange.write`, `reprchange.derived`, `reprchange.owner`

## Question

Should the author of two padded headers be able to prove their conversion
without deriving either byte class? [RFC 0187](../design/rfcs/0187-proof-directed-reinterpretation.md)
recommends the middle option.

1. Keep RFC 0111 alone. Byte derives and structural coercion remain the only
   routes. This has the smallest implementation but excludes the two headers.
2. Add an explicit target snapshot and a checked proof. Keep `coerce`,
   `transmute`, derives and their contracts. Give the two families a common
   semantic proof. Keep access, loans and exclusive allocation changes as
   distinct machine operations. Validate the compiler's translation for each
   supported constructor before exposing it. Block unsupported constructors.
3. Also remove the existing classes and automatic APIs. That costs source
   compatibility and requires another decision about inference and diagnostics.

Option 2 changes the exclusivity of
[the derive decision](../design/decisions/transmute-needs-a-derive.md).
It keeps author control through construction rights and exported theorems.
It preserves the [separate conveniences](../design/decisions/coerce-apart-from-transmute.md)
and [one checked transmute](../design/decisions/one-transmute-that-always-needs-the-proof.md).
The additional explicit operation always requires proof.

The owner decision covers the seven proposed rules together, including the
restriction to lawful mutable projections. It would authorize a subsequent
model-first build, subject to the RFC's verification gates. It would leave
changes to current syntax, shared ownership, pinning, lifetime recovery,
atomic protocols, arbitrary wide pointers and ABI promises for separate
decisions. A smaller first release may expose moves and shared reads alone
until the checked mutable and allocation paths are ready.

## Log

### 2026-12-29, Lean experiment and source audit

The design study recovered the two proof families over a common model.
It also found why equality of canonical encodings is insufficient and why a
mutable loan needs a restoration law. The independent Rust audit found
several operations whose key premise lies outside representation. The RFC
remains a draft for review. No decision has been recorded.
