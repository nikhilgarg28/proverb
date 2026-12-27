import Reference.Types
import Proverb.CoreSpec.Exec
import Proverb.CoreSpec.Prim

namespace Ground
open Proverb.CoreSpec Reference.Types

-- All supported integer spellings with an explicit target pointer size.
-- spec: types.primitive
theorem widths (target : Nat) :
    intNames.map (fun n => width n target) =
      [8, 16, 32, 64, 128, target, 8, 16, 32, 64, 128, target] := by
  rfl

def InRange (w : Nat) (s : Bool) (n : Int) : Prop :=
  if s then -(2 ^ (w - 1) : Int) ≤ n ∧ n < 2 ^ (w - 1)
  else 0 ≤ n ∧ n < 2 ^ w

theorem fitsRange (w : Nat) (s : Bool) (n : Int) :
    Prim.fits w s n = true ↔ InRange w s n := by
  cases s <;> simp [Prim.fits, InRange]

def value (m : Nat) (neg : Bool) : Int := if neg then -(m : Int) else m

-- Exact bounds, including the asymmetric negative limit. The sign is a syntax fact.
-- spec: types.literal.range
theorem literal (name : String) (bits m : Nat) (neg : Bool) :
    literalFits name m neg bits = true ↔
      (neg = true → signed name = true) ∧
      InRange (width name bits) (signed name) (value m neg) := by
  have pos (k : Nat) : 0 < (2 : Nat) ^ k := Nat.pow_pos (by decide)
  have cast (k : Nat) : (2 : Int) ^ k = ↑((2 : Nat) ^ k) := by simp
  have hp := pos (width name bits - 1)
  cases s : signed name <;> cases neg <;>
    simp only [literalFits, s, value, InRange, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq, cast, Bool.not_true, Bool.not_false, Bool.and_eq_true] <;>
    simp only [true_implies, false_implies, true_and, false_and]
  · exact ⟨fun h => ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h⟩, fun h => Int.ofNat_lt.mp h.2⟩
  all_goals omega

-- The Chapter 13 checker agrees with its declarative judgment on integer constants.
-- The type annotation's width and size flag are inputs, as in ConstOk.
-- spec: core.check.literal
theorem constant (n : Int) (w : Nat) (sg z : Bool) (T : CTy Unit Unit) :
    constTy (.int n w sg z) = .ok T ↔ ConstOk (.int n w sg z) T := by
  cases sg <;> simp only [constTy, need, decide_eq_true_eq] <;> split
  all_goals
    constructor
    · simp [Bind.bind, Except.bind, pure, Except.pure, throw]
      all_goals intro t; subst T
      all_goals first | apply ConstOk.unsigned <;> omega | apply ConstOk.signed <;> omega
    · intro h; cases h <;> first | rfl | omega

-- The actual source and Core acceptance tests compose. A negation marker on an
-- unsigned literal has already been ruled out before the signed value is emitted.
theorem crosses (name : String) (target m : Nat) (neg z : Bool)
    (positive : 0 < width name target) (legal : neg = true → signed name = true) :
    literalFits name m neg target = true ↔
    (constTy (.int (value m neg) (width name target) (signed name) z) :
      Chk (CTy Unit Unit)) = .ok (.int (width name target) (signed name) z) := by
  rw [literal, constant, and_iff_right legal]
  cases s : signed name
  · constructor
    · intro h; exact .unsigned (And.left h) (And.right h)
    · intro h; cases h; exact ⟨by assumption, by assumption⟩
  · constructor
    · intro h; exact .signed positive (And.left h) (And.right h)
    · intro h; cases h; exact ⟨by assumption, by assumption⟩

-- Ordinary checked addition aborts exactly on an out-of-range mathematical sum.
-- spec: ops.split
theorem addAbort (w : Nat) (s : Bool) (x y : Int) :
    Prim.arith .add .checked w s x y = .abort ↔ ¬ InRange w s (x + y) := by
  rw [← fitsRange]
  simp [Prim.arith, Prim.byMode, show (Prim.Mode.checked == .flag) = false from rfl]

-- Given a fit proof the run cannot distinguish checked and proved addition.
-- spec: ops.checked.elide
theorem elide (w : Nat) (s : Bool) (x y : Int) (bound : InRange w s (x+y)) :
    Prim.arith .add .checked w s x y = Prim.arith .add .proved w s x y := by
  simp [Prim.arith, Prim.byMode, (fitsRange ..).mpr bound]
  <;> rfl

-- Negative zero demonstrates why dropping the sign before checking is unsound.
-- spec: ops.int.neg
theorem negativeUnsigned (name : String) (p m : Nat) (h : signed name = false) :
    literalFits name m true p = false := by
  simp [literalFits, h]

-- On the admitted domain the primitives give truncating division and remainder.
-- Overflow of the quotient is excluded, as is the signed MIN/-1 remainder pair.
-- spec: ops.int.div
theorem divRem (w : Nat) (a b : Int) (nz : b ≠ 0)
    (q : InRange w true (a.tdiv b)) (r : InRange w true (a.tmod b))
    (_allowed : ¬ (a = -(2 ^ (w - 1)) ∧ b = -1)) :
    Prim.arith .div .proved w true a b = .int (a.tdiv b) ∧
    Prim.arith .rem .proved w true a b = .int (a.tmod b) := by
  simp [Prim.arith, Prim.byMode, nz, (fitsRange ..).mpr q, (fitsRange ..).mpr r]
  <;> rfl

-- Overflow flag of an addition, including sums below the lower bound.
-- spec: ops.int.variants
theorem flag (w : Nat) (s : Bool) (x y : Int) :
    Prim.arith .add .flag w s x y = .bool true ↔ ¬ InRange w s (x+y) := by
  rw [← fitsRange]
  change Prim.Result.bool (!(Prim.fits w s (x + y))) = .bool true ↔ _
  simp

-- For checked integer conversions the only successful answer is the original value.
-- spec: ops.int.convert
theorem convert (w : Nat) (s : Bool) (x y : Int) :
    Prim.convert .checked w s x = .int y ↔ InRange w s x ∧ x = y := by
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

end Ground
