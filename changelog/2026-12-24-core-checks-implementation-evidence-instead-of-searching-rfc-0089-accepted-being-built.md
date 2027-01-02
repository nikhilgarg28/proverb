# Core checks implementation evidence instead of searching (RFC 0089, accepted, being built)

2026-12-24

- Core used to select a trait implementation itself wherever a trait had to
  hold. Elaboration now writes the evidence, an implementation or a bound in
  scope, and Core checks it by substitution and equality
  (`core.check.evidence`, `elab.evidence`).
- Bounded types and associated types carry evidence, and an associated type
  normalizes only by it (`core.check.instance`, `core.ty.assoc`).
- The size of a logical type in an implementation's head counts every constant
  in its term (`core.check.impl.founded`).
