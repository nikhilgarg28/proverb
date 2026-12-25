# The signature of a trait's logic fn cannot leave a proof to find

- **Kind:** task
- **Status:** open
- **Blocks:** laws of a trait about a partial fn, such as `l[i]`
- **Rules:** `logic.hole`, `logic.facts.flow`

## Goal

```proverb
logic fn sub(a: Nat, b: Nat) -> Nat needs(@(b <= a)) { a - b }

trait Tr {
    // P0300, "a proof left to find here"
    logic fn law(a: Nat, b: Nat) -> @(b <= a ==> sub(a, b) === sub(a, b));
}
```

## Required behavior

The trait is accepted, and an implementation states and proves the same law.

## Where

`logic_fn_parts` in `compiler/crates/elab/src/from_typed/logic.rs` gives each
proof of an ordinary signature a definition (`lifted::Signature`). A member's type is
a field of its trait's interface, so the definition would have to be closed over the
fields before it.

## Log

### 2026-12-23

Found with [left-side-facts-outside-logic-bodies](left-side-facts-outside-logic-bodies.md).
