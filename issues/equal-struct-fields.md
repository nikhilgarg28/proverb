# Do equal structs have equal fields for a hole?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25
- **Blocks:** nothing
- **Rules:** `logic.hole.fact`

## Question

When a hole knows `x === y` for two structs, should it also know `x.f === y.f` for a
field that the goal or a fact reads, as
[RFC 0141](../design/rfcs/0141-equal-structs-have-equal-fields.md) says?

## Options

1. Keep the step in `_`. Recommended.
2. Take it out. Each contract about a C object behind an `Own` needs a written proof.

## Log

### 2026-12-25, raised

Found while building RFC 0115's `Own` (PR #755): no contract about an object held by
an `Own` was proved by `_`. Checking std takes the same time with and without the
step, about 72 s of CPU.

### 2026-12-25, the owner

Asked "Keep the new step where `_` knows equal structs have equal fields?" on a card
in the project thread "Migrate large C++ codebases gradually", the owner chose
option 1 at 17:30Z.
