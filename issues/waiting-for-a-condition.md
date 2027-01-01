# How does a thread wait until a value behind a lock meets a condition?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0231, accepted 2027-01-01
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
- 2026-12-31: a fresh review found the design right and four faults in the text: comparisons that can't be stated on
  snapshots, an example that was refused as written, sentences that promised too much of what a condition can't do, and
  a chosen fiber that nobody runs. The contract is now stated on models, a chosen entry keeps its place in the list,
  and the model and the prototype were changed to what the text says.
- 2026-12-31: every `Mutex` gets the pointer (`design/decisions/mutex-has-a-pointer-to-those-that-wait.md`).
- 2026-12-31: `lock_when` was tried in std. The scope owns the condition and holds a `Ref` to the `Mutex`, and the `?`
  for a cancelled wait stands in the block: a `?` in the line of `using` keeps its one meaning, a failure before the
  block is entered. The text and the examples now have this form, and the RFC gives the times.
- 2027-01-01: a second review found that the design holds. The RFC now says why an entry keeps its place while a fiber
  sleeps (it is lent until it is taken out), and the examples bind the scope before `using`, so they don't need
  RFC 0233. Proposed.
- 2027-01-01: accepted (`design/decisions/rfc-0231-accepted.md`).
