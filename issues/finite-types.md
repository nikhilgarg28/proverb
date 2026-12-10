# Finite types

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0045 on 2026-12-10
- **Blocks:** RFC 0045; the inline-size checks in the type checker and Core
- **Rules:** `types.decl.finite`

## Scope

Nothing rejects a struct or enum that holds itself inline, so a type
check accepts `struct S { s: S }` and Core's class and layout queries on
such a type never end. [RFC 0045](../design/rfcs/0045-finite-types.md)
proposes the rule.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| F1 | How is a cycle through an associated type rejected? | (a) over the declaration graph: a field naming `T::Out` holds whatever any implementation defines `Out` to hold inline; (b) direct cycles over the declarations, cycles through associated types at instantiation with a depth limit; (c) no associated type in an inline field | (a): decidable once per package, no depth limit (RFC 0044 forbids one), and `Option<I::Item>` stays accepted |

## Log

### 2026-12-10, RFC 0045

The owner chose F1 (a) on 2026-12-10 at 02:00Z, in the thread that builds
type checking, before the RFC was written. RFC 0045 states it.

The owner accepted RFC 0045 on 2026-12-10 at 02:20Z. `types.decl.finite`
is in chapter 2.
