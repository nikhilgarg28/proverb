# Which places may later `using` heads change?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance and landing of RFC 0233
- **Rules:** `ops.using`, `ops.using.head`, `ops.using.order`, `ops.try`, `ops.try.linear`

## Question

Nikhil chose propagation from the head operand before scope entry. Please accept or decline the separate proposal to store owned calls and parenthesized struct literals through scope exit. An owned success payload from `?` itself needs the same storage.

How much protection does an earlier **existing place** get while a later head runs? Today the compiler selects and holds the first place before evaluating the second, though all entries wait. Chapter 6 requires left-to-right component evaluation and holds before entry. It does not say what happens if the second evaluation replaces the contents of the first place. See the [open example](../litmus/ops-using/change-first-place-in-second-head.open.prvb).

| Choice | Effect |
|---|---|
| Preserve early scope holds | The example is rejected as a conflicting borrow. A failing second head may release a first hold, even though no scope was entered. This is the recommendation. It preserves the compiler's current interleaving and avoids a new rule for invalidated places. Rust also holds the first borrow while evaluating the second in `(&mut a, f(&mut a)?)`. |
| Delay scope holds | The direct local in the example can be updated and entered with its new contents. Indexed or accessor-derived places then need a rule for cases where evaluating the next head would invalidate the selected place. |
| Delay scope holds, reject invalidation | Allow a later head to operate while scope entry is pending, but require an earlier selected place to remain valid until it can be held. Ordinary borrows used to select a place follow RFC 0227. Decide whether replacing the contents of a direct local counts as invalidation, and how to explain a rejection at an accessor or index. |

The choices preserve reverse exit order, the requirement to restore permissions on exit, and the facts supplied by entry. They differ on when a competing write is legal and on what the failure path needs to release.

The cost of early holds is that a later head cannot access an overlapping place in a way that conflicts with the hold, even if it eventually fails. Releasing an unentered hold adds no scope call that the program can observe. The trial follows early holds while the owner decision stays open.

## Log

### 2026-12-31, RFC 0233

The requested failure ordering and the current place evaluation and hold ordering diverge for mixed heads. Raised before the trial.

### 2026-12-31, design review

The overseeing thread recommended early holds and authorized a reversible trial. The owner choice remains open.
