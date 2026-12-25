# Types that contain each other, and logic fns that call each other

- **Kind:** decision
- **Status:** open
- **Blocks:** facts about syntax trees and other types that contain each other
- **Rules:** `types.group`, `types.group.params`, `types.group.snapshot`, `types.group.logical`, `types.group.size`, `logic.fn.total.group`, `core.decl.inductive.group`

## Question

`Expr` holds a `Stmt` and `Stmt` holds an `Expr`. RFC 0108 (its Q6) left
such types for a later RFC.
[RFC 0127](../design/rfcs/0127-types-that-contain-each-other.md) proposes it.

| # | Question | Options | Recommended |
|---|---|---|---|
| Q1 | How does a program say that types belong together? | (a) It does not: the compiler finds the cycle, as Rust does. (b) A block, `mutual { .. }`, as in Lean | (a): today's programs already contain such types, and they compile and run |
| Q2 | May types in one group have different type parameters? | (a) No: the same ones, passed on unchanged. (b) Yes | (a): Lean's kernel has the same condition. With (b) the kernels need a new form of declaration. A type that needs fewer parameters can still list them all |
| Q3 | How do logic fns that call each other show that they end? | (a) Each has `#[decreases(e)]`, and each call has a smaller measure. (b) Also without a measure, when each call is on a part of what was matched | (a) first. Through `Box` and `Vec` a measure is needed in any case. (b) saves a few lines for logical types that hold each other directly, and can be added later without breaking a program |
| Q4 | May declared propositions name each other too? RFC 0070 (D5) said it is better added for types and propositions together | (a) Later. (b) In this RFC | (a): a proof has no size, so induction on two such propositions needs Q3 (b) first. One proposition with an index says the same today |

## Log

### 2026-12-25

The owner asked why such types are left out of RFC 0108, and wants them in a
follow-up RFC right after it.
