# Some judgements of std run out of time in Lean

- **Kind:** task
- **Status:** closed
- **Closed by:** the shorter range proofs of PR PRNUM

`cargo xtask diff-library` gives Lean's kernel every judgement that checking
std's bodies rests on. It refuses none. For 13 functions it doesn't finish
one: `not`, `wrapping_sub` and `overflowing_sub` of the unsigned types.
`UNFINISHED` in `compiler/xtask/src/proof_library.rs` lists them. The check fails if another
function joins them, or if one of them starts to finish.

The cause is a numeral next to a variable. Lean's kernel computes with
numerals at once only in a term without free variables, and otherwise counts
down from them.

From `x < 2^w`, Core writes the proof that a result is in range as
`Nat.ble.sound x (2^w - 1) (Nat.ble.complete (succ x) (2^w) h)`. To see that
this fits, Lean first compares `succ x` with `x`, and unfolds an `x` such as
`(a + 2^w - b) % 2^w` to do so. `le_of_succ_le_succ'`, which the prelude has,
proves the same without the comparison. The compiler's checker and the Lean
model both write this term (`Kernel.lean`), so both would change.

## Log

### 2026-12-25, project thread "Speed up checking std"
Found when the check was written. The time limit is 2,000,000 heartbeats a
judgement; with 30,000,000 the ones tried still didn't finish.

### 2026-12-25, project thread "Redesign the term store for speed"
Lean now finishes `negative` of the signed types. A second cause was the last
step of a linear proof, a comparison of two sums that named variables without
need. `linear` writes no such step since RFC 0147.

### 2026-12-26, project thread "Redesign the term store for speed"
Core now writes the range proofs with `Nat.le_of_succ_le_succ'` and
`Nat.succ_le_succ'`, in the compiler and in the model. Lean finishes every
judgement, so the list is gone: a judgement that runs out of time fails the
check.
