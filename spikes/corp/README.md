# Heap Corp

Can one rule for checking a machine step support both fractional reading and concurrent updates of the same allocation, with all knowledge of PointsTo in a library?

**Yes for the subset below.** Two complete programs start with empty memory and no Shares, allocate a cell, fork, join, take the result and free the cell. Both programs have proofs for every input and every interleaving. The rules that say what a Share permits are part of the Heap library. A separate machine rule specifies what counts as a conflict.

This is a Lean 4.36.0 experiment for Proverb at `9c9c8afd3`. It makes no changes to the production checker, code generators, standard library or specification. The Proverb-shaped examples below are proposed notation. The linked Lean files are executable definitions and proofs.

## 1. The native machine

[Machine.lean](Machine.lean) imports only Lean's Std. It has no Stake, Corp, permission or verification code.

```text
MachineState = (memory, thread tree)
memory       = (next fresh block number, block → absent | vacant | plain(u32) | atomic(u32))
thread tree  = done(word) | fault | call(op, continuation) | fork(left, right, continuation)
```

A pointer identifies a single aligned word block. Identities never repeat. A continuation represents the rest of a thread, including values already loaded. Its input type depends on the operation. Only alloc returns a pointer. The instruction tree can include nested fork/join. At each step the scheduler may choose either active child. Both must finish before the parent resumes with their results. There are no background threads left behind by a join.

| Operation | Physical effect | Footprint |
| --- | --- | --- |
| alloc | Fresh vacant block | Fresh |
| init | Change a vacant block into plain or atomic storage | Exclusive |
| plain load, store | Read or replace an initialized ordinary word | Read or exclusive |
| atomic load, store | Read or replace an initialized atomic word | Atomic |
| fetchAdd | Return the old word and add a delta modulo 2³² in one step | Atomic |
| cas | Return the observed word and replace it only on a match | Atomic |
| take | Return the word and leave the block vacant | Exclusive |
| free | Release a vacant block | Exclusive |

An invalid operation faults. The physical interpreter never checks a Share. Sequential consistency means a single order of memory steps consistent with each thread's execution order. Atomic read-modify-write is one step. A plain read followed by a plain write is two. The machine also defines conflicts on enabled accesses to one block. Two reads can coexist, as can two atomic accesses. Every other combination conflicts. This conservative rule includes equal-value writes. Different block identities are independent in this model.

## 2. General rules for a Corp

[Corp.lean](Corp.lean) reuses the five existing [Ledger laws](../../lean/Proverb/Ledger.lean) under the name StakeRules. A Stake describes what is held. A Share is a holding of that Stake issued by a particular Corp. The proof parameter C fixes the issuer throughout this experiment. All client Shares from that one Corp are summarized in one aggregate, separately for each thread. There is no runtime ledger.

```proverb
// Sketch of the two interfaces
trait StakeRules<S> {
    logic fn empty() -> S
    logic fn join(a: S, b: S) -> S
    logic fn valid(s: S) -> Prop
}

trait Charter<S: StakeRules, Record> {
    logic fn interpret(m: Memory) -> Record
    logic fn balanced(master: Record, issued: S) -> Prop
    logic fn permits(s: S, p: Ptr, access: Access) -> Prop
}
```

StakeRules laws apply to all Stakes, including combinations that represent a conflict.

1. Joining in either order gives the same result.
2. Regrouping joins gives the same result.
3. Joining empty changes nothing.
4. Every part of a valid aggregate is valid.
5. Empty is valid.

The Corp supplies its own interpretation, balance and access policy, with three checked obligations.

1. A balanced aggregate is valid.
2. Adding a compatible Share preserves previously granted access.
3. Two compatible holdings can only grant simultaneous accesses that the machine permits together.

**Why two predicates?** A half Share is valid by itself. It cannot by itself be the entire issued ownership of an initialized ordinary word. Balance describes the complete state. It can require exact accounting, even when validity accepts fractions.

### One machine step

For instruction op, caller input p and result contract Q, the generic rule requires the following for every machine memory m and external holding f.

```text
permits(p, footprint of op)                     if the op has a footprint
balanced(interpret(m), join(p, f))
    ⇒ exec(m, op) succeeds with result v and new memory m'
    ⇒ there is a returned holding q with Q(v, q)
       and balanced(interpret(m'), join(q, f))
```

The Lean definition requires both physical success and the postcondition. The caller cannot choose a convenient m or f. At a fork, p must split into the two child inputs. While one child steps, the other's holdings are part of f. The join continuation receives both child outputs. No proof material passes through the native instruction stream.

A pure Exchange leaves the master record fixed and must preserve balance with every possible outside holding. It cannot change a stored 42 to a 93. A store has to justify a new record against actual execution. This spike specializes to a grounded Corp with no inventory of nested Assets. The record is the authority held by the interpretation. A future protected-storage layer could hold these Shares.

## 3. Heap is a library

[Stake.lean](Stake.lean) defines the Stake type and proves all eight obligations. There is one Heap Corp per execution, with one entry per block. Its interpretation reads the current native memory. The Charter requires exact equality between each issued aggregate and the entry specified by this table.

| Actual cell | Required aggregate | May split into |
| --- | --- | --- |
| Absent | Empty | Empty |
| Vacant | Uninit | No smaller nonempty part |
| Plain(v) | PointsTo(v) | Half(v) + Half(v) |
| Atomic(v) | Counter(v) | Ticket(a) + Ticket(b) when a + b = v modulo 2³² |

Two halves must agree on the word. A ticket tracks the holder's contribution and promises no particular current value. Two tickets add their credits. Any incompatible combination produces the invalid Stake called clash. The same algebra applies independently at each address.

[Heap.lean](Heap.lean) proves contracts by unfolding the actual machine operations. Read with half works because balance forces the other half to agree and fixes the value in the machine. A full owner can update because balance proves everyone else holds empty at that address. The proof for fetchAdd quantifies over the other thread's unknown contribution x. Starting with Ticket(a) and Ticket(x), the machine contains a + x. Adding d produces (a + x) + d, which balances with Ticket(a + d) and that same Ticket(x). The hardware returns the old value, but this library method makes no promise about its precise value to a ticket holder. CAS is specified for exclusive Counter ownership in this version.

## 4. End to end

[Examples.lean](Examples.lean) contains the executable programs and library proofs. Here is the effective sequence in each.

```text
readers(21)                         increments(1,1)
  alloc → Uninit                      alloc → Uninit
  init plain 21 → PointsTo(21)        init atomic 0 → Counter(0)
  fork                                fork
    Half(21)  │ Half(21)                Ticket(0)   │ Ticket(0)
    load → 21 │ load → 21               fetchAdd(1) │ fetchAdd(1)
    Half(21)  │ Half(21)                Ticket(1)   │ Ticket(1)
  join → PointsTo(21)                 join → Counter(2)
  store 21 + 21 → PointsTo(42)
  take → 42 + Uninit                  take → 2 + Uninit
  free → Empty                        free → Empty
  return 42                           return 2
```

Both programs return the value taken from the actual cell. Arithmetic is explicitly wrapping u32 in the test machine, separate from ordinary Proverb's checked source arithmetic.

The generic safety theorem covers every finite scheduler prefix. No active thread has faulted, no conflicting pair is enabled, and the machine has a next step or has returned a result satisfying the postcondition. [Total.lean](Total.lean) adds termination for the two concrete program families. For any u32 inputs, every scheduling choice leads to the expected wrapping sum with ALL blocks freed, in eight steps for readers and seven for increments. This counts abstract machine steps, including join, without a separate fork-start instruction.

## 5. How this can fail

[Negative.lean](Negative.lean) checks failure modes using explicit counterexamples or impossibility proofs.

* The empty ledger cannot manufacture PointsTo. A pure exchange cannot change the recorded word.
* An unowned load has no proof for every initial memory. A half holder cannot free or store.
* A half holder storing the very same value **passes the value-only check**. The access rule blocks it. Two same-value ordinary writers have no valid certificate.
* Replacing atomic increment with load followed by store admits a schedule returning 1 for two increments. Lean proves that this program has no certificate from empty ownership for any postcondition.

[Bridge.lean](Bridge.lean) relates each successful ordinary operation to [Proverb.Dyn](../../lean/Proverb/Dyn.lean) for the u32 subset. It unfolds the repository's reference operations, including its physical init opcode for a word overwrite. It does not import existing PointsTo proofs. The correspondence is one-way. The existing interpreter provides no atomic or scheduling behavior to compare.

## Scope

This is a native abstract machine expressed in Lean. No hardware instructions were emitted. The model covers one word per allocation, one Heap Corp, halves, structured fork/join, and sequential consistency. It excludes byte aliasing, address reuse, pointers stored in memory, weak ordering, general thread IDs and scheduling, allocation failure, resource-carrying values, and verified backend lowering. In particular, physically stored bytes and provenance require further work before the model could justify native code generation.

## Reproduction and results

Run from the Proverb checkout with Lean and Lake 4.36.0 and Python 3 on PATH.

```sh
python3 spikes/corp/run.py
```

The runner builds Proverb.Ledger and Proverb.Dyn in a fresh temporary copy of the Lean project, checks the spike modules with warnings as errors, runs [Tests.lean](Tests.lean), audits theorem dependencies, then compiles three weakened variants in temporary files. It leaves the checkout untouched.

On this checkout, the command finished in about 45 seconds. All 67 theorems checked with dependencies limited to propext, Classical.choice and Quot.sound. Both reader orders gave 42 from 21. Both atomic orders gave 2. Four of six schedules for the non-atomic control gave 1. The executable tests also covered compare-exchange success and failure, wraparound, neighboring cells, fresh identities, invalid accesses and 200 deterministic pseudo-random input pairs. The mutation checks caught a half granting write access, two readers disagreeing on the stored word, and an increment forgetting its owner's accumulated credit. Earlier development builds failed during proof construction and were fixed before this clean run.

The schedule counts are executable observations. The scheduling theorems use the independent inductive Step relation. No production suite, Rust compiler changes, hardware concurrency tests or native code generation were part of the experiment.
