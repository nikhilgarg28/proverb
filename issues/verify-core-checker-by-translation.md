# Proving the compiler's core checker instead of testing it

- **Kind:** design
- **Status:** later

## Scope

The compiler's core checker is trusted and is compared with the Lean checker by testing ([the trust model](../design/TRUST.md), `trusted.core-checker`). A tool that translates safe Rust into Lean definitions could turn that into a proof: translate the checker, and prove it gives the verdict of `lean/Proverb/Check.lean` on every program.

## Questions it must answer

- Whether the checker, once rewritten for speed, stays inside what such a tool translates.
- Whether the proof is worth more than running the Lean checker itself on the program being built.

## Not proposed

Writing the compiler in C and verifying it through a formal semantics of C, or verifying the compiler's LLVM IR. Formal semantics exist for both (for C chiefly outside Lean; for LLVM IR in Rocq, and for a subset in Lean), but a proof about a whole compiler at either level is far more work than a proof about its source, and only the checker and the kernel need one: the rest of the compiler is not trusted.

## Log

### 2026-11-30, conversation with the owner

Raised by the owner.
