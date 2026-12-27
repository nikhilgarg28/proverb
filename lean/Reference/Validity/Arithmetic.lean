import Reference.Validity.Integer
import Proverb.CoreSpec.Prim

/-! Mathematical behavior of the integer primitives shared by the two
interpreters. Operand evaluation, mode selection and source obligations
are separate judgments. Width zero has no two's-complement interpretation. -/
namespace Reference.Validity.Integer
open Proverb.CoreSpec

-- spec: core.check.prim ops.split
theorem fitsRange (w : Nat) (s : Bool) (x : Int) :
    Prim.fits w s x = true ↔ InRange s w x := by
  cases s <;> simp [Prim.fits, InRange]

/-- The unique representative of the original bits in the destination range. -/
-- spec: ops.int.convert ops.int.variants
def Represents (s : Bool) (w : Nat) (x y : Int) : Prop :=
  InRange s w y ∧ y % (2 ^ w) = x % (2 ^ w)

-- spec: ops.int.convert ops.int.variants
private theorem double (w : Nat) (hw : 0 < w) :
    (2 : Int) ^ w = 2 ^ (w - 1) * 2 := by
  cases w with
  | zero => contradiction
  | succ k => exact Int.pow_succ 2 k

-- spec: ops.int.convert ops.int.variants
theorem wrap_preserves (w : Nat) (hw : 0 < w) (s : Bool) (x : Int) (h : InRange s w x) :
    Prim.wrap w s x = x := by
  cases s with
  | false =>
    simp [Prim.wrap, Int.emod_eq_of_lt h.1 h.2]
  | true =>
    have h₁ : -(2 ^ (w - 1) : Int) ≤ x ∧ x < 2 ^ (w - 1) := h
    have := double w hw
    by_cases hx : x < 0
    · have r : x % 2 ^ w = x + 2 ^ w :=
        (Int.add_emod_right x (2 ^ w)).symm.trans (Int.emod_eq_of_lt (by omega) (by omega))
      simp [Prim.wrap, r, show x + 2 ^ w ≥ (2 : Int) ^ (w - 1) by omega]
    · have r : x % 2 ^ w = x := Int.emod_eq_of_lt (by omega) (by omega)
      simp [Prim.wrap, r, show ¬x ≥ (2 : Int) ^ (w - 1) by omega]

-- spec: ops.int.convert ops.int.variants
theorem wrap_iff (w : Nat) (hw : 0 < w) (s : Bool) (x y : Int) :
    Prim.wrap w s x = y ↔ Represents s w x y := by
  constructor
  · rintro rfl
    have p : 0 < (2 : Int) ^ w := Int.pow_pos (by decide)
    have := double w hw
    have lo := Int.emod_nonneg x (b := (2 : Int) ^ w) (by omega)
    have hi := Int.emod_lt_of_pos x p
    constructor
    · cases s with
      | false => exact ⟨lo, hi⟩
      | true => simp [InRange, Prim.wrap]; split <;> omega
    · simp only [Prim.wrap]
      split <;> simp
  · rintro ⟨fit, same⟩
    have h : Prim.wrap w s x = Prim.wrap w s y := by simp only [Prim.wrap, same]
    exact h.trans (wrap_preserves w hw s y fit)

-- spec: ops.int.variants core.check.prim
theorem wrapping (w : Nat) (hw : 0 < w) (s : Bool) (x y : Int) :
    Prim.byMode .wrapping w s x = .int y ↔ Represents s w x y := by
  rw [← wrap_iff w hw]
  have mode : (Prim.Mode.wrapping == .flag) = false := rfl
  by_cases fit : Prim.fits w s x = true
  · simp [Prim.byMode, mode, fit, wrap_preserves w hw s x ((fitsRange ..).mp fit)]
  · simp [Prim.byMode, mode, fit]

-- spec: ops.int.convert
theorem truncate (w : Nat) (hw : 0 < w) (s : Bool) (x y : Int) :
    Prim.convert .wrapping w s x = .int y ↔ Represents s w x y :=
  wrapping w hw s x y

-- spec: ops.int.convert ops.checked.elide
theorem truncate_exact (w : Nat) (hw : 0 < w) (s : Bool) (x : Int) :
    Prim.convert .wrapping w s x = .int x ↔ InRange s w x := by
  rw [truncate w hw]
  simp [Represents]

-- Legacy IR mode only. RFC 0003 withdrew checked addition from ordinary built-ins.
-- spec: ops.split
theorem addAbort (w : Nat) (s : Bool) (x y : Int) :
    Prim.arith .add .checked w s x y = .abort ↔ ¬ InRange s w (x + y) := by
  rw [← fitsRange]
  simp [Prim.arith, Prim.byMode, show (Prim.Mode.checked == .flag) = false from rfl]

-- Comparison with the legacy mode on fitting inputs. This grants no permission
-- to emit a checked addition in current Core.
-- spec: ops.checked.elide
theorem elide (w : Nat) (s : Bool) (x y : Int) (bound : InRange s w (x+y)) :
    Prim.arith .add .checked w s x y = Prim.arith .add .proved w s x y := by
  simp [Prim.arith, Prim.byMode, (fitsRange ..).mpr bound]
  <;> rfl

-- On the admitted domain the primitives give truncating division and remainder.
-- Overflow of the quotient is excluded, as is the signed MIN/-1 remainder pair.
-- spec: ops.int.div
theorem divRem (w : Nat) (a b : Int) (nz : b ≠ 0)
    (q : InRange true w (a.tdiv b)) (r : InRange true w (a.tmod b))
    (_allowed : ¬ (a = -(2 ^ (w - 1)) ∧ b = -1)) :
    Prim.arith .div .proved w true a b = .int (a.tdiv b) ∧
    Prim.arith .rem .proved w true a b = .int (a.tmod b) := by
  simp [Prim.arith, Prim.byMode, nz, (fitsRange ..).mpr q, (fitsRange ..).mpr r]
  <;> rfl

-- Overflow flag of an addition, including sums below the lower bound.
-- spec: ops.int.variants
theorem flag (w : Nat) (s : Bool) (x y : Int) :
    Prim.arith .add .flag w s x y = .bool true ↔ ¬ InRange s w (x+y) := by
  rw [← fitsRange]
  change Prim.Result.bool (!(Prim.fits w s (x + y))) = .bool true ↔ _
  simp

-- The legacy checked conversion helper returns the original value on success.
-- The current proved conversion in the interpreter is covered by Runtime.
-- spec: ops.int.convert
theorem convert (w : Nat) (s : Bool) (x y : Int) :
    Prim.convert .checked w s x = .int y ↔ InRange s w x ∧ x = y := by
  rw [← fitsRange]
  simp [Prim.convert, Prim.byMode, show (Prim.Mode.checked == .flag) = false from rfl]
  split <;> simp_all

-- For unsigned remainder infer fit and both bounds from the operand preconditions.
-- spec: ops.result-facts
theorem remainder (w : Nat) (x y : Int) (hx : 0 ≤ x) (hy : 0 < y) (bound : y < 2 ^ w) :
    ∃ r, Prim.arith .rem .proved w false x y = .int r ∧ 0 ≤ r ∧ r < y := by
  have lo := Int.tmod_nonneg y hx
  have hi := Int.tmod_lt_of_pos x hy
  have fits : Prim.fits w false (x.tmod y) = true :=
    (fitsRange ..).mpr ⟨lo, Int.lt_trans hi bound⟩
  refine ⟨x.tmod y, ?_, lo, hi⟩
  simp [Prim.arith, Prim.byMode, show y ≠ 0 by omega, fits]
  <;> rfl

-- spec: core.check.prim
inductive Holds (x y : Int) : CmpOp → Prop where
  | eq : x = y → Holds x y .eq
  | ne : x ≠ y → Holds x y .ne
  | lt : x < y → Holds x y .lt
  | le : x ≤ y → Holds x y .le
  | gt : y < x → Holds x y .gt
  | ge : y ≤ x → Holds x y .ge

-- The six integer primitives reflect exactly the corresponding mathematical facts.
-- spec: core.check.prim
theorem compare (op : CmpOp) (x y : Int) :
    Prim.cmp op x y = true ↔ Holds x y op := by
  constructor
  · cases op <;> simp [Prim.cmp] <;> intro h <;> constructor <;> exact h
  · intro h; cases h <;> simp_all [Prim.cmp]

end Reference.Validity.Integer
