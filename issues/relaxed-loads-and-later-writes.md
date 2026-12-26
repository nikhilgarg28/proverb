# May a `Relaxed` load see a write that comes later?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner chose 1 on 2026-12-26 (RFC 0163)
- **Blocks:** atomics whose steps are proved (step 3 of RFC 0134's build)
- **Rules:** `mach.thread`

## Question

C++20 lets this end with `a == 1` and `b == 1`, if all four steps are `Relaxed`:

```
// thread 1                 // thread 2
a = x.load();               b = y.load();
y.store(1);                 x.store(1);
```

Each thread sees what the other one writes afterwards. ARM allows it too, by doing a store before an earlier load.
The theorem that checked threads never race assumes that it doesn't happen, and so do the published proofs about
Rust's library (ORC11). `mach.thread` excludes only the case where a value comes out of nothing.

1. **Exclude it.** On x86-64 nothing changes. On ARM, RISC-V and POWER the compiler puts a branch that does nothing
   after a `Relaxed` load. For 43 concurrent data structures on ARMv8 this cost nothing on average and 6.3% at
   most ([Ou and Demsky, 2018](https://peizhaoo.github.io/drafts/oopsla18_oota_extended.pdf)). `Relaxed` is then slightly
   stronger than in C++.
2. **Keep C++'s rule** and list the assumption as trusted.
3. **Prove more.** No published logic for proofs of this kind is known to us to cover all that C++20 allows here. This
   would be research.

**Recommendation:** 1. The theorem then holds for what the compiler makes, at almost no cost. C code that uses
`memory_order_relaxed` on the same data keeps C's rule, and is trusted as all C code is.

## Log

- 2026-12-26: found while proving RFC 0134's rules in the Lean model. RFC 0160 describes the gap.
- 2026-12-26: the owner chose 1 ([record](../design/decisions/relaxed-loads-see-no-later-write.md)). RFC 0163 has the rule.
