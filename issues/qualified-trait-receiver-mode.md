# Receiver mode in a trait-qualified call

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision on PR #72
- **Rules:** `mod.method.clash`, `fn.method`, `values.modes.call-site`

## Question

For a trait with `fn n(&self) -> u32`, does the caller write `A::n(&s)`
or `A::n(s)`? The RFC 0006 method-collision acceptance fixture uses
`A::n(s)` inside a function taking `s: &S`. The general call rule requires a
borrow marker on an explicit argument and exempts the receiver in dot syntax.
The existing long qualification applies the ordinary explicit-argument rule.

- **Require explicit borrowing.** Use `A::n(&s)` with the same convention as
  `<S as A>::n(&s)`. Amend the package fixture after the owner decides.
- **Borrow at the qualified receiver.** Accept `A::n(s)` with the method
  signature's receiver mode. Specify whether long qualification follows the
  same rule and how an explicit marker participates.

The first option preserves the existing explicit argument convention.
Explicit trait selection is independent of how the receiver borrow is written.

## Log

### 2026-12-03, PR #72

Executing the accepted fixture reached unsupported short-call lowering.
Reading the fixture alongside the call-mode rule exposed a difference in
receiver spelling. Dot calls and the import and method-scope work proceed
independently.

### 2026-12-03, owner decision

The owner chose explicit receiver modes. For an `&self` method, short
`A::n(&s)` and long `<S as A>::n(&s)` both write the borrow on the first
argument. The RFC and its fixtures are corrected in design PR #57.
