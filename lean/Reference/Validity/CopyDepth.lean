import Reference.Validity.Copy

/-! A family for which the structural Copy rule has no open premises.
Each step is an array of length one with a Copy element. -/
namespace Reference.Validity.CopyDepth
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: core.ctx.own.cell
def arrays : Nat → Ty
  | 0 => .bool
  | n + 1 => .array (arrays n) (.lit 1)

-- spec: core.ctx.own.cell
theorem normalized (P : Program) (n : Nat) : normTy P (arrays n) = arrays n := by
  induction n with
  | zero => simp [arrays, normTy, normalizeTypeShape]
  | succ n ih =>
    simp only [arrays, normTy, normalizeTypeShape] at ih ⊢
    rw [ih]

/-- Copy derivations for the Boolean and array constructors of the
ownership rule. The length is arbitrary and consumes no evidence. -/
-- spec: core.ctx.own.cell
inductive Admits : Ty → Prop where
  | boolean : Admits .bool
  | array : Admits t → Admits (.array t n)

-- spec: core.ctx.own.cell
theorem every_depth (n : Nat) : Admits (arrays n) := by
  induction n with
  | zero => exact .boolean
  | succ _ inner => exact .array inner

-- spec: core.ctx.own.cell
theorem sufficient (P : Program) (n k : Nat) (fits : n < k) :
    isCopyF P k (arrays n) = true := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => contradiction
    | succ k => rw [isCopyF, normalized]; rfl
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [isCopyF, normalized]
      exact ih k (by omega)

end Reference.Validity.CopyDepth
