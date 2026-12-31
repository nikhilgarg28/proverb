# How does a thread wait until a value behind a lock meets a condition?

- **Kind:** decision
- **Status:** open
- **Blocks:** queues between threads, thread pools, and the background thread of the LevelDB port
- **Rules:** `std.lock.block`, `std.lock.when`, `std.cell.lock`, `fn.closure.function`

## Question

Is [RFC 0231](../design/rfcs/0231-lock-when.md) accepted? In it, whoever frees a lock checks the conditions of
those that wait in `lock_when`, and wakes one whose condition holds. A condition's answer has to follow from what
proofs know of the value, and a closure can be one.

**Recommendation:** accept it.

## Log

- 2026-12-31: three ways were compared: the text of RFC 0134, where the woken thread checks; whoever unlocks
  checks; condition variables. The second was chosen (`design/decisions/lock-when-checked-by-who-unlocks.md`).
- 2026-12-31: asked whether a condition that depends on more than the value can be ruled out by a proof. A trial
  shows that a contract over snapshots does it, so the RFC has it as the trait `Condition`.
- 2026-12-31: asked whether every `Mutex` grows by a pointer for the list. Open.
