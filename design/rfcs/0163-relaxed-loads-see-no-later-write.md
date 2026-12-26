# RFC 0163: A `Relaxed` load never sees a write that comes later

- **Status:** accepted
- **Issue:** issues/relaxed-loads-and-later-writes.md
- **Supersedes:** none

## Summary

C++20 lets two threads each see what the other one writes only afterwards. Proverb rules that out. On x86-64 nothing
changes. On ARM, RISC-V and POWER the compiler puts a branch that does nothing after a `Relaxed` load. The owner
chose this rule on 2026-12-26 ([record](../decisions/relaxed-loads-see-no-later-write.md)), and this RFC writes it
down. The compiler has no atomics yet, so no program changes.

## Motivation

```
// thread 1                 // thread 2
a = x.load(Relaxed);        b = y.load(Relaxed);
y.store(1, Relaxed);        x.store(1, Relaxed);
```

In C++20 this can end with `a == 1` and `b == 1`. ARM allows it by doing a store before an earlier load.

The proofs about threads go step by step: what a step takes was put there by a step before it. The theorem in the
Lean model that checked threads never race therefore assumes that no step sees a later write. So do the published
proofs about Rust's library, whose model is ORC11. Without this RFC that would be an assumption about the CPU that is
false on ARM.

## Design

`mach.thread` gets one more sentence. Take the order that has each step before the later ones of its thread, and each
write before the steps that read from it. This order has no cycle, whatever the orders of the steps are.

In the example, thread 1's load comes before its store, thread 2's load reads from that store and comes before the
store that thread 1's load reads from. That is a cycle, so one of `a` and `b` is 0.

The rule covers the promise that `mach.thread` already makes, that no value comes from a cycle of reads and writes
that justify each other. `Relaxed` stays weaker than `Acquire`: it still carries nothing over from the thread that
wrote the value (`mach.atomic.step`).

What a backend has to do:

- **x86-64:** nothing in the CPU, which never does a store before an earlier load.
- **ARM, RISC-V and POWER:** after an atomic step that reads and is no acquire, a conditional branch on the value
  read, to the next instruction. These CPUs do no later store before such a branch is decided. That includes steps
  that read and write, such as `fetch_add`, whose result is then kept in a register even if the program ignores it.
  Where a branch on the value follows anyway, as in `Arc::clone`, which tests the count, no second one is needed.
- **Everywhere:** the compiler itself moves no store before an earlier atomic step that reads.

In asm code the contract of a `Relaxed` load promises the same. On a CPU that needs the branch, `foundation::arch`
declares such a load together with it, as one instruction with one contract. An acquire load needs none.

C code that uses `memory_order_relaxed` on the same data keeps C's rule. It is trusted, as all C code is, and its
declaration now claims this too.

## Rules

| Rule | Examples |
|---|---|
| `mach.thread` | `litmus-packages/threads/shared-counter.accept.json`, `litmus-packages/threads/spawn-and-join.accept.json` |
| `asm.instr.atomic` | `litmus-packages/threads/asm-exchange.accept.json`, `litmus-packages/threads/asm-half-of-an-atomic.reject.json` |

No example can show the new sentences, because a program that is accepted before it is accepted after it. What changes
is which results a run may have.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | The assumption of the no-race theorem follows from the rule. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | One more branch after a `Relaxed` read on ARM, RISC-V and POWER. |
| Modules, compilation and caching | None. |
| C interoperability | A declaration of C code that shares atomics with Proverb also claims that this code sees no later write. |
| Diagnostics | None. |
| Trust model and Lean model | A backend is trusted to emit the branch, as it is trusted with every other order. The model's executions get the rule as a law. |

## Alternatives

**Keep C++'s rule** and list the assumption as trusted. Nothing gets slower, and the theorem says less than it seems
to on ARM.

**Prove more.** No published logic for proofs of this kind is known to us to cover all that C++20 allows here.

**An acquire load for each `Relaxed` one.** It is simpler, but it also orders later loads, which costs more.

## Prior art

Boehm and Demsky proposed this rule for C++ in "Outlawing Ghosts" (MSPC 2014). Ou and Demsky measured it for ARMv8 in
["Towards Understanding the Costs of Avoiding Out-of-Thin-Air Results"](https://peizhaoo.github.io/drafts/oopsla18_oota_extended.pdf)
(OOPSLA 2018): for 43 concurrent data structures the branch cost nothing on average and 6.3% at most. C++ has not
taken it. LLVM has [a proposal for a flag](https://discourse.llvm.org/t/rfc-strengthen-relaxed-atomics-implementation-behind-mstrict-rlx-atomics-flag/74473),
which Arm opposed as a default.

## Unresolved questions

None. The build of atomics (step 3 of RFC 0134) emits the branch, and checks for each CPU that it is in the output.
