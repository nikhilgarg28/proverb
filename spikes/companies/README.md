# Companies

Can ordinary library rules express a lifetime loan, field ownership, a reusable
arena slot, a mutex and deadlock prevention using one exchange rule? Where must
the language or runtime still participate?

**Result.** The same rule works in the Lean models below. A checked exchange
protects other shareholders and accounts for storage. A library also needs to
control which exchanges are available. The compiler on main checks a rank
comparison at a call site. Its Chapter 13 path stops at a custom permission in a
contract. This is a model and two compiler probes. No production rule changed.

## What the checker would have to know

A Company is one instance of a Charter. A Share carries a Stake in that
instance. A user-facing `perm` can hide one or more Shares. Its owner must
account for it even though it erases. The spike models a Stake as a count of
each right. An Asset here is a full initialized cell identified by its origin
and slot. A Company can hold zero Assets. These are deliberately restricted
choices for the experiment.

[Companies.lean](Companies.lean) defines `Exchange`. For every possible set of
Shares held by others and every compatible store, consuming the input Shares
and issuing the output Shares must leave those same other Shares valid.
For each cell, old store plus deposit must equal new store plus withdrawal.
The total may never exceed one. The proofs are local. No program has to scan
a global table to perform a library call. The proof cost in a production
checker remains unmeasured.

[Machine.lean](Machine.lean) separates two obligations. Moving a payload
transfers the Assets it carries and empties the source. The language must
still make that operation exclusive, prevent reuse of the source, and check
all paths for losses and copies. A pure Lean proposition can be reused. These
proofs alone do not implement a linear type checker. The model treats each
Company in isolation. A real implementation also needs fresh instance
identity, sealing, and a proof that erased steps agree with actual places.

## Following one lifetime

Imagine two units of Live and one heap cell. Each line describes a change
to the same loan. Names below are the Stakes in the model.

| Operation | Share movement | Where is the cell permission? |
| --- | --- | --- |
| Lend | Lender keeps Claim. Borrower gets CanEdit and Live(2) | Company |
| Split | Live(2) becomes Live(1) and Live(1) | Company |
| Begin edit | CanEdit and one Live become MustReturn | Borrower |
| Finish edit | MustReturn and the updated permission restore CanEdit and one Live | Company |
| Freeze | CanEdit becomes ReadView. The view can be copied | Company |
| Read | Show ReadView together with one Live | Company |
| End | Gather both Live units and exchange them for Ended | Company |
| Reclaim | Claim and Ended become Claimed and Ended | Lender |

MustReturn explains the obligation while the borrower has the cell. Reserving
a Live unit makes ending impossible until return. A copied ReadView is harmless
after Ended because there is no Live left. Claimed is the Company's record
that it paid out. The loan uses a fixed positive count of Live units.
The model leaves inert records outstanding. Retirement of all the wrappers,
automatic scope handling, reborrowing and arbitrary nested lifetimes are open.

[Heap.lean](Heap.lean) pairs machine-controlled states with Uninit or PointsTo
and connects take, init and a guarded read to Proverb.Memory. A client cannot
change Uninit to PointsTo by itself. [Integration.lean](Integration.lean)
composes arena insertion, lending, a single-unit lifetime, interpreter take
and init, return, freeze, end, reclaim, removal and stale-handle rejection.
For every replacement integer the interpreter reads that value and leaves
every other block unchanged. The concrete input has two blocks. The model
works with whole cells and uses the existing interpreter operations. It
does not establish byte validity, transmutation, stack references or a
production memory model.

[Fields.lean](Fields.lean) gives each field its own Missing or Present Share.
Filling deposits the payload's holdings and extracting returns them.
Finishing a pair needs both fields present, even if neither owns any cells.
[Arena.lean](Arena.lean) also tests ordinary structural moves. An arena
uses a copyable handle and an exclusive slot record. Checking the handle
requires the right origin, slot, generation and stored state. Generations
are unbounded here. The proof `rawRewind` demonstrates why an unrestricted
exchange can invalidate the library's promise by restoring an old generation.
Seal the slot record and expose only insert, lend, giveBack and remove.

## What owns the lock order?

[Locks.lean](Locks.lean) models each Mutex Company separately. An atomic
success must supply the transition of the physical bit. The client receives
the protected cell and an UnlockRight. Release requires the invariant on the
new value. A failed acquisition cannot withdraw the cell. This is a contract
for atomics. There is no concurrent machine or memory-order proof here.

[Context.lean](Context.lean) adds one Company **per task** in one common
ranking domain. It holds no cells. Its unique Context lists all held locks
and any pending request. Each guard contains a second Share from that
Company, indexed by its lock. The Charter requires an exact match. The
Context alone cannot be reset while a guard remains. Before blocking, the
requested rank must exceed every held rank. A successful acquisition adds
a guard, and release removes that specific guard. Locks can be released out
of order. The library must pair these changes with the physical mutex steps.

For example, a task holding rank 10 may request rank 20. The task holding
20 cannot request 10. Every edge around a cycle would strictly increase
rank, including the edge back to the start. `certifiedAcyclic` proves this
for every finite path, assuming each task's context matches the actual
owners and waits. The board is a specification. A running implementation
could use erased task permissions and static rank proofs.

That assumption matters. A task must have one context, cannot make an empty
replacement or hand its guards to another task behind the library's back,
and cannot bypass the check on any blocking path. Independent ranking domains
cannot safely be mixed without a rule connecting them. The proof excludes
cycles involving participating exclusive locks. It gives no fairness,
starvation or scheduling guarantee and does not cover joins, channels,
condition variables, upgrades, or an owner that never releases a lock.

## Reproducing the experiment

From the repository root at `9c9c8afd3` with Linux x86-64, Lean/Lake 4.36.0,
Python 3, a C toolchain and Rust 1.100.1, run

```sh
(cd compiler && cargo build --locked -p proverb-driver)
PATH="$PWD/compiler/target/debug:$PATH" python3 spikes/companies/run.py
```

Use `--lean-only` to omit the compiler probes. The runner copies the Lean
project to a temporary directory, builds Proverb.Memory, checks each module
with warnings as errors, runs the interpreter test, audits public theorem
dependencies and changes four definitions in temporary copies to ensure
the intended proofs fail. The compiler probes use the built-in standard
library. A cold sysroot build may take several minutes.

The rank example [order.prvb](order.prvb) uses concrete logical ranks.
The executable returns 42 after discharging a proof at the call to enter.
It contains no real lock. [context.prvb](context.prvb) is an expected
failure probing the next required compiler feature. [explore.py](explore.py)
independently enumerates the reachable schedules of two tasks and two
exclusive locks. Requests and grants are separate steps.

The experiment does not run the full compiler test suite or compare
production checker performance. No compiler or standard library code was
changed. In particular, the existing trusted lifetime functions remain.

### Observed results

The driver built with `cargo build --locked -p proverb-driver` using a
temporary target directory. The final `python3 -u run.py` run used a warm
standard library cache and a fresh Lean build. It completed in about 42
seconds. Earlier exploratory probes used a reduced standard library while
the full build warmed up. A cold probe timed out at 120 seconds. The final
run used the full standard library.

* The C and Cranelift binaries both exited 42. Changing 20 to 5 or 10 gave
  P0312. Relaxing the equal case to allow equality succeeded. The custom
  permission probe gave P0900, “a permission this stage did not type”.
* Lean checked 66 public theorems. The audit reported only propext,
  Classical.choice and Quot.sound. Keeping the source after a move, ignoring
  a generation, forgetting the reserved Live unit, and allowing equal ranks
  each broke the expected proof. The interpreter read 73 after replacing
  42, left the neighbor at 7 and got stuck on the freed read.
* Strict ranks 10 and 20 reached 37 states. Strict ranks 7 and 7 reached 23.
  Both were cycle free. Allowing equal ranks or hiding held locks each
  reached 81 states and admitted both self-deadlock and two-task deadlock.

### Other designs to try

These are proposals, outside the checked experiment.

| Company | Stakes and rule | What else has to hold |
| --- | --- | --- |
| Region, as in Rust GhostCell | One branded edit key controls an arbitrary graph of nodes. A shared key permits only reads | Fresh brands, controlled node access and nonescaping borrows |
| Actor mailbox | Sending takes the unique right to a message graph. Receiving issues that right to one consumer | No usable mutable aliases into the graph, and a real queue operation |
| Session | Each endpoint has a current step. For a request, the next allowed step is one corresponding reply or cancellation | Endpoints must agree with delivery and buffering. This alone cannot force a reply |
| Device buffer | CPU access and device ownership alternate. Completion is required before reuse | The completion event and memory visibility must come from the device boundary |
| Bounded pool | A checkout exchanges one available slot for one return obligation | Exactly one pool identity and real accounting for cancellation and failure |

The best next compiler test is to pass one indexed task context through a
function, split off a guard, then try losing the guard, resetting the
context or acquiring a lower-ranked lock. A successful implementation should
reject all three through ordinary permission checks and library proofs,
with no compiler recognition of lock names.
