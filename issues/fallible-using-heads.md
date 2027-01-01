# Should `using` take owned heads and hold each head early?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance and landing of RFC 0233
- **Rules:** `ops.using`, `ops.using.head`, `ops.using.order`, `ops.try`, `ops.try.linear`

## Owned heads

Should `using` accept owned calls and parenthesized struct literals as heads? **Recommendation to Nikhil: yes.** They can use the storage an owned success payload already needs and follow the cleanup order of an explicit `let`. A `!Discard` value still needs a binding so the program can consume it.

## Early holds

Should each component hold its place and `Holds` and choose `Needs` and `NeedsMut` before the next head runs? **Recommendation to Nikhil: yes.** This preserves the trial's interleaving and avoids a rule for places a later head invalidates. The [open example](../litmus/ops-using/change-first-place-in-second-head.open.prvb) distinguishes the choices for places.

[A lock holding `Suspend`](../litmus/ops-using/suspend-head-after-lock.reject.prvb) blocks a later receive that needs `&mut Suspend`. [Swapping the heads](../litmus/ops-using/suspend-head-before-lock.accept.prvb) lets the receive finish before the lock holds it. A later head cannot use up a permission already selected for entry and exit.

| Choice | Effect |
|---|---|
| Preserve early scope holds | The example is rejected as a conflicting borrow. A failing second head may release a first hold, even though no scope was entered. This is the recommendation. It preserves the compiler's current interleaving and avoids a new rule for invalidated places. Rust also holds the first borrow while evaluating the second in `(&mut a, f(&mut a)?)`. |
| Delay scope holds | The direct local in the example can be updated and entered with its new contents. Indexed or accessor-derived places then need a rule for cases where evaluating the next head would invalidate the selected place. |
| Delay scope holds, reject invalidation | Allow a later head to operate while scope entry is pending, but require an earlier selected place to remain valid until it can be held. Ordinary borrows used to select a place follow RFC 0227. Decide whether replacing the contents of a direct local counts as invalidation, and how to explain a rejection at an accessor or index. |

The choices preserve reverse exit order, the requirement to restore permissions on exit, and the facts supplied by entry. They differ on when a competing write is legal and on what the failure path needs to release.

The cost of early holds is that a later head cannot access an overlapping place in a way that conflicts with the hold, even if it eventually fails. Releasing an unentered hold adds no scope call that the program can observe. The trial follows early holds while Nikhil’s decision stays open.

## Log

### 2026-12-31, RFC 0233

The requested failure ordering and the current place evaluation and hold ordering diverge for mixed heads. Raised before the trial.

### 2026-12-31, design review

The overseeing thread recommended early holds and authorized a reversible trial. Nikhil’s choice remains open.
