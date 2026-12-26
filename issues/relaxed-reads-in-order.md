# Correct what RFC 0163 asks of a backend

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0168, accepted 2026-12-26
- **Blocks:** atomics whose steps are proved (step 3 of RFC 0134's build)
- **Rules:** `mach.thread`, `asm.instr.atomic`, `mod.prelude`

## Question

RFC 0163 keeps a `Relaxed` load from seeing a later write. Its fresh review came after it was accepted, and found that
its text allows such a result through a thread's end and its join, and that its way to compile it has gaps. Shall
RFC 0168 correct it?

1. **Accept RFC 0168.** The order includes start and join. Each atomic read that is no acquire is followed by a branch
   that the compiler can't remove or move stores across. No program and no decision changes.
2. **Use an acquire load instead of the branch.** This is simpler to build and slower on ARM, since later loads wait
   too.

**Recommendation:** 1.

## Log

- 2026-12-26: a fresh reader checked RFC 0163 on main. The rule and the use of a branch hold. Corrected in RFC 0168:
  start and join in the order; steps with `Release` that read; a branch in the source is not enough; how the compiler
  is held back; chapter 121's "one machine instruction"; RFC 0134's table; that the figures come from one board.
- Not checked: the manuals of ARM, RISC-V and POWER, and no CPU has run it.
- 2026-12-26: the owner accepted RFC 0168.
