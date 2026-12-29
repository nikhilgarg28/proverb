import Reference.Validity.Runtime

/-! Obligations on resolved integer arithmetic at positive widths.
The unsigned operands are represented by nonnegative integers, before
any subtraction or multiplication takes place. -/
namespace Reference.Validity.Integer
open Proverb.CoreSpec Proverb.CoreSpec.Run

/-- Rows of the proof-slot table for the ordinary binary arithmetic
operators and unary negation. Only signed values have a negation row.
The last index is what the caller must prove. -/
-- spec: ops.by.ops ops.by.prop ops.no-test
inductive Owes (w : Nat) :
    Bool → (OpMode → Intrinsic) → List (List Cell) → Int → Prop → Prop where
  | uadd : InRange false w a → InRange false w b →
      Owes w false (.arith .add) [[.int a], [.int b]] (a + b) (a + b < 2 ^ w)
  | usub : InRange false w a → InRange false w b →
      Owes w false (.arith .sub) [[.int a], [.int b]] (a - b) (b ≤ a)
  | umul : InRange false w a → InRange false w b →
      Owes w false (.arith .mul) [[.int a], [.int b]] (a * b) (a * b < 2 ^ w)
  | iadd : InRange true w a → InRange true w b →
      Owes w true (.arith .add) [[.int a], [.int b]] (a + b)
        (-(2 ^ (w - 1)) ≤ a + b ∧ a + b < 2 ^ (w - 1))
  | isub : InRange true w a → InRange true w b →
      Owes w true (.arith .sub) [[.int a], [.int b]] (a - b)
        (-(2 ^ (w - 1)) ≤ a - b ∧ a - b < 2 ^ (w - 1))
  | imul : InRange true w a → InRange true w b →
      Owes w true (.arith .mul) [[.int a], [.int b]] (a * b)
        (-(2 ^ (w - 1)) ≤ a * b ∧ a * b < 2 ^ (w - 1))
  | neg : InRange true w a →
      Owes w true .neg [[.int a]] (-a) (a ≠ -(2 ^ (w - 1)))

variable {w : Nat} {s : Bool} {op : OpMode → Intrinsic} {args : List (List Cell)}
    {x : Int} {P : Prop}

-- spec: ops.by.ops ops.by.prop ops.no-test
theorem obligation_iff (h : Owes w s op args x P) : P ↔ InRange s w x := by
  cases h with
  | umul ha hb =>
    have lo := Int.mul_nonneg ha.1 hb.1
    simp [InRange, lo]
  | _ => simp [InRange] at * <;> omega

-- spec: ops.by.ops ops.by.prop ops.no-test
theorem admitted_step (h : Owes w s op args x P) (proof : P) (hw : 0 < w)
    (size : Bool) (ins : List Kernel.Ty) (heap : Heap) :
    prim (op .proved) (.int w s size) ins args heap = .ok ([.int x], heap) := by
  have hcalc : Calculation op args x := by cases h <;> constructor
  exact proved_result hcalc hw ((obligation_iff h).mp proof) size ins heap

end Reference.Validity.Integer
