# Some judgements of std run out of time in Lean

- **Kind:** task
- **Status:** open

`cargo xtask diff-library` gives Lean's kernel every judgement that checking
std's bodies rests on. It refuses none. For 17 functions it doesn't finish
one: `not`, `wrapping_sub` and `overflowing_sub` of the unsigned types and
`negative` of the signed ones. `UNFINISHED` in
`compiler/xtask/src/proof_library.rs` lists them. The check fails if another
function joins them, or if one of them starts to finish.

Both causes are numerals next to a variable. Lean's kernel computes with
numerals at once only in a term without free variables, and otherwise counts
down from them.

- **The range proof of a result.** From `x < 2^w`, Core writes
  `Nat.ble.sound x (2^w - 1) (Nat.ble.complete (succ x) (2^w) h)`. To see that
  this fits, Lean first compares `succ x` with `x`, and unfolds an `x` such as
  `(a + 2^w - b) % 2^w` to do so. `le_of_succ_le_succ'`, which the prelude
  has, proves the same without the comparison. The compiler's checker and the
  Lean model both write this term (`Kernel.lean`), so both would change.
- **The last step of a linear proof.** `Lin.farkas` compares two sums. A
  part such as `Lin.ineg (Int.ofNat x)` is 0 whatever `x` is, but it names
  `x`. Writing the 0 in the certificate would solve it.

## Log

### 2026-12-25, project thread "Speed up checking std"
Found when the check was written. The time limit is 2,000,000 heartbeats a
judgement; with 30,000,000 the ones tried still didn't finish.
