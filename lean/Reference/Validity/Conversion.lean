import Reference.Validity.Runtime

/-! Chapter 37 proof obligations on resolved integer operands. All widths
in this file are for a single selected target. This separates the mathematical
requirement from the frontend decision to permit an explicit proof slot. -/
namespace Reference.Validity.Integer
open Proverb.CoreSpec Proverb.CoreSpec.Run

/-- Exactly the rows of the conversion table. No slot means no extra
premise. The input already satisfies the source type's invariant. -/
-- spec: ops.by.prop ops.by.ops ops.as.value
def CastFact (s : Bool) (w : Nat) (t : Bool) (d : Nat) (x : Int) : Prop :=
  match s, t with
  | false, false => d < w → x < 2 ^ d
  | false, true => d ≤ w → x < 2 ^ (d - 1)
  | true, false => 0 ≤ x ∧ (d < w → x < 2 ^ d)
  | true, true => d < w → -(2 ^ (d - 1)) ≤ x ∧ x < 2 ^ (d - 1)

-- spec: ops.by.ops ops.as.value
def Narrow (s : Bool) (w : Nat) (t : Bool) (d : Nat) : Prop :=
  match s, t with
  | false, false | true, true => d < w
  | false, true => d ≤ w
  | true, false => True

-- spec: ops.by.prop ops.as.value
theorem powMono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Int.le_refl _
  · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) h)

-- spec: ops.as.value ops.by.prop
theorem castFact_iff {s t : Bool} {w d : Nat} {x : Int} (src : InRange s w x) :
    CastFact s w t d x ↔ InRange t d x := by
  have pos : 0 < (2 : Int) ^ (d - 1) := Int.pow_pos (by decide)
  cases s <;> cases t <;> simp only [CastFact, InRange, Bool.false_eq_true, ↓reduceIte] at *
  · by_cases h : d < w
    · omega
    · have := powMono (Nat.le_of_not_lt h); omega
  · by_cases h : d ≤ w
    · omega
    · have := powMono (show w ≤ d - 1 by omega); omega
  · by_cases h : d < w
    · omega
    · have := powMono (show w - 1 ≤ d by omega); omega
  · by_cases h : d < w
    · omega
    · have := powMono (show w - 1 ≤ d - 1 by omega); omega

/-- A real witness exists for every signedness/width combination which
requires a slot. A non-narrowing pair needs no individual proof. -/
-- spec: ops.by.ops ops.as.value
theorem narrow_iff (s : Bool) (w : Nat) (hw : 0 < w) (t : Bool) (d : Nat) (hd : 0 < d) :
    Narrow s w t d ↔ ∃ x, InRange s w x ∧ ¬ InRange t d x := by
  constructor
  · intro narrow
    have p : 0 < (2 : Int) ^ d := Int.pow_pos (by decide)
    have q : 0 < (2 : Int) ^ (d - 1) := Int.pow_pos (by decide)
    have r : 0 < (2 : Int) ^ (w - 1) := Int.pow_pos (by decide)
    cases s <;> cases t <;> simp only [Narrow, InRange, Bool.false_eq_true, ↓reduceIte] at *
    · have := Int.pow_lt_pow_of_lt (a := 2) (by decide) narrow
      exact ⟨2 ^ d, by omega⟩
    · have := Int.pow_lt_pow_of_lt (a := 2) (by decide) (show d - 1 < w by omega)
      exact ⟨2 ^ (d - 1), by omega⟩
    · exact ⟨-1, by omega⟩
    · have := Int.pow_lt_pow_of_lt (a := 2) (by decide) (show d - 1 < w - 1 by omega)
      exact ⟨2 ^ (d - 1), by omega⟩
  · rintro ⟨x, src, bad⟩
    have impossible : ¬ CastFact s w t d x := mt (castFact_iff src).mp bad
    cases s <;> cases t <;> simp_all [CastFact, Narrow] <;> omega

-- spec: ops.by.ops ops.as.value
theorem implicit_cast {s t : Bool} {w d : Nat} {x : Int}
    (hw : 0 < w) (hd : 0 < d) (src : InRange s w x) (automatic : ¬ Narrow s w t d)
    (sourceSize destSize : Bool) (heap : Heap) :
    prim (.convert .wrapping) (.int d t destSize) [.int w s sourceSize]
        [[.int x]] heap = .ok ([.int x], heap) := by
  have fit : InRange t d x := Classical.byContradiction fun bad =>
    automatic ((narrow_iff s w hw t d hd).mpr ⟨x, src, bad⟩)
  exact (cast_value (fromWidth := w) (fromSigned := s) hd fit sourceSize destSize heap).2

-- spec: ops.by.prop ops.as.value
theorem explicit_cast {s t : Bool} {w d : Nat} {x : Int}
    (hd : 0 < d) (src : InRange s w x) (fact : CastFact s w t d x)
    (sourceSize destSize : Bool) (heap : Heap) :
    prim (.convert .proved) (.int d t destSize) [.int w s sourceSize]
        [[.int x]] heap = .ok ([.int x], heap) :=
  (cast_value (fromWidth := w) (fromSigned := s) hd ((castFact_iff src).mp fact)
    sourceSize destSize heap).1

end Reference.Validity.Integer
