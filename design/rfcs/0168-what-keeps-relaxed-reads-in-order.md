# RFC 0168: What keeps a `Relaxed` read before later stores

- **Status:** proposed
- **Issue:** issues/relaxed-reads-in-order.md
- **Supersedes:** none

## Summary

RFC 0163 says that no step sees a write that comes later. A fresh reader checked it after it was accepted. The rule
stays, but its text left out two orders, and what it asked of a backend was not enough to get it. This RFC corrects
both, and adds `Send` to the names that need no import, which RFC 0134 forgot. Atomics are not built yet, so no program changes. Nothing here has been run on a CPU.

## Motivation

**Start and join.** All steps are `Relaxed`:

```
// thread T             // main                 // thread U
a = x.load();           t.join();               b = y.load();
                        y.store(1);             x.store(1);
```

With `a == 1` and `b == 1`, T saw a write that comes after its own end. RFC 0163 speaks of the steps of one thread and
of reads, and T's load and `main`'s store are in two threads, so its text allows this. The Lean proof that checked
threads never race assumes that it can't happen.

**Reads of other steps.** RFC 0163 describes a branch after each atomic read that is no acquire, but the rule for asm
code speaks only of `Relaxed` ones. An add with the order `Release` reads too, and on ARM a later store may go before
that read.

**A branch in the source is no branch in the machine code.** RFC 0163 lets a backend leave its branch out where one on
the value follows anyway:

```
let r = x.load();
let v = if r == 0 { 1 } else { 2 };     // often compiled without a branch
z.store(v);
w.store(5);                             // may then go before the load
```

**The compiler itself.** LLVM and C may move a store before a `Relaxed` load, and may delete a branch to the next
instruction. RFC 0163 forbids both, but doesn't say how a backend prevents them.

## Design

**The order** (`mach.thread`) is that of everything that happens before something else, together with each write
before the steps that read from it. It has no cycle. So it covers the steps of one thread, the start of a thread and
its join.

**Which steps.** Every atomic step that reads and is no acquire needs the branch: a `Relaxed` load, a `Relaxed` or
`Release` step that reads and writes, and a failed `compare_exchange` whose order for that case is `Relaxed`. The
value read goes to a register that the branch tests, also where the program ignores it. A plain read needs none: a
checked program has no race, so what a plain read sees was written before it.

**How a backend does it.** After such a step it places a piece of inline assembly that takes the value read, says that
it touches memory, and holds the branch. On x86-64 the piece is empty. The compiler can't remove it, and moves no
store across it. The branch is always there, whatever the program does with the value. A backend that has no such
inline assembly, or a CPU whose manual doesn't say that a branch orders later stores, uses the acquire form of the
step, which is always allowed.

So the rows `load, Relaxed` and `add, Relaxed` of the table in RFC 0134 gain a branch on aarch64 and RISC-V.

**Asm code.** Chapter 121 says that a call of an instruction is one machine instruction, that the compiler adds no
other, and that no declared instruction orders memory between threads. Atomic instructions are exceptions to the last,
since RFC 0134. An atomic instruction with its branch is declared as a fixed pair, and counts as one instruction in
chapter 121. Its declaration names the flags that the pair changes, if any.

**`Send` without an import.** The accepted examples of RFC 0134 write `Send` and `?Send` without an import, as code
does with `Copy` and `Discard`. Its text forgot to add the name to the table in `mod.prelude`, and this RFC does so.

**Cost.** The figures that RFC 0163 cites, nothing on average and 6.3% at most, were measured on one ARMv8.0 board.
They say nothing about RISC-V, POWER or the newer `ldadd` instructions.

## Rules

| Rule | Examples |
|---|---|
| `mach.thread` | `litmus-packages/threads/shared-counter.accept.json`, `litmus-packages/threads/spawn-and-join.accept.json` |
| `mod.prelude` | `litmus-packages/threads/generic-code-takes-a-local-handle.accept.json`, `litmus-packages/threads/generic-code-without-the-mark.reject.json` |
| `asm.instr.atomic` | `litmus-packages/threads/asm-exchange.accept.json`, `litmus-packages/threads/asm-half-of-an-atomic.reject.json` |

As with RFC 0163, no example can show the new sentences on order: they say which results a run may have, not which programs
are accepted.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | The rule is now the one that the Lean proof assumes. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | A branch after each atomic read that is no acquire on ARM, RISC-V and POWER, also where the program tests the value itself. |
| Modules, compilation and caching | `Send` needs no import. A declaration of that name hides it. |
| C interoperability | None beyond RFC 0163. |
| Diagnostics | None. |
| Trust model and Lean model | `trusted.atomics` names what a backend is trusted with. The Lean model stays as it is. |

## Alternatives

**Leave the branch out where the machine code has one anyway.** The compiler would have to look at the final machine
code, on every path to a later store. It saves one instruction that the CPU predicts well.

**An acquire load everywhere.** It needs no inline assembly, but it orders later loads too, which costs more on ARM.

## Prior art

Ou and Demsky (cited in RFC 0163) also had to keep LLVM from removing their branches, by turning off passes. Inline
assembly that takes a value and touches memory is the usual way to hold an order in C, for example in Linux's
`barrier()` and its control dependencies.

## Unresolved questions

None. The build of atomics tests each target for the instructions, and runs the two-thread program of RFC 0163 many
times on aarch64.
