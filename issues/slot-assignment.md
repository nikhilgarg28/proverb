# Assignment to a partial field

- **Kind:** decision
- **Status:** open
- **Blocks:** sugar for initializing a standard slot
- **Rules:** `values.open.assign`, `values.drop.union`, `ops.union`, `core.check.assign`

## Question

When the destination has type `std::partial::Slot<T>`, should `p.x = a`
accept a payload of type `T`? Today the programmer writes `p.x.write(a)`
for initialization. Ordinary assignment accepts a whole slot.

## Options

1. Keep the explicit call. The method signature already describes the
   state change. The usual assignment typing and diagnostics are sufficient.
2. Allow a payload in ordinary assignment. Select a whole-slot assignment
   when the right side has the destination type. Otherwise accept a payload
   only when the destination is the standard slot and the right side has
   exactly its payload type. Elaborate to the checked `write` operation.
   Require evidence of Empty and exclusive access. Never retry a failed
   proof as an overwrite or infer a replacement from a Full tag.
3. Use separate initialization syntax. This avoids a type-directed choice,
   at the cost of a new operator and a second spelling of the standard call.

With option 2, `p.x = 4` can use the payload type to check the literal.
For nested slots, assigning a `Slot<u32>` to a `Slot<Slot<u32>>` initializes
the outer slot. Assigning `Slot::Empty` could instead denote a whole slot
of either type. Prefer the existing whole-slot interpretation whenever
it type checks, or require `write` for ambiguous expressions. An unconstrained
generic destination cannot select initialization.

Any sugar needs tests for a second write, a take followed by a write,
a dynamic index with side effects evaluated once, aliases and inaccessible
fields, a linear payload, and a user type with a method named `write`.
The explicit method should remain available in every case.

## Log

### 2026-12-13, PR #233

Raised while implementing partial construction. Option 2 would reuse
the standard method's preconditions and postconditions. No new assignment
rule has been adopted.
