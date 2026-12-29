import Reference.Validity.Stage
import Reference.Types

/-! Integer admission after the spelling, magnitude, sign and target have
been resolved. These proofs deliberately do not assume type inference
or the checker's choice of integer width is correct. -/
namespace Reference.Validity.Integer
open Reference.Types

/-- Spelling, signedness and width. Only the two word types depend on the target. -/
-- spec: types.primitive
inductive Format (target : Nat) : String → Bool → Nat → Prop where
  | i8 : Format target "i8" true 8
  | i16 : Format target "i16" true 16
  | i32 : Format target "i32" true 32
  | i64 : Format target "i64" true 64
  | i128 : Format target "i128" true 128
  | isize : Format target "isize" true target
  | u8 : Format target "u8" false 8
  | u16 : Format target "u16" false 16
  | u32 : Format target "u32" false 32
  | u64 : Format target "u64" false 64
  | u128 : Format target "u128" false 128
  | usize : Format target "usize" false target

variable {n : String} {t w : Nat} {s : Bool}

-- spec: types.primitive
theorem layout (h : Format t n s w) : signed n = s ∧ width n t = w := by
  cases h <;> refine ⟨?_, rfl⟩ <;> simp only [signed, String.startsWith_string_iff,
    String.startsWith_string_eq_false_iff] <;> decide

/-- No reliance on the catch-all width for unknown names. -/
-- spec: types.primitive
theorem names (n : String) (t : Nat) : n ∈ intNames ↔ ∃ s w, Format t n s w := by
  simp only [intNames, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨_, _, by constructor⟩
  · rintro ⟨s, w, h⟩
    cases h <;> simp

-- spec: types.literal.range
def InRange (s : Bool) (w : Nat) (v : Int) : Prop :=
  if s then -(2 ^ (w - 1) : Int) ≤ v ∧ v < 2 ^ (w - 1)
  else 0 ≤ v ∧ v < 2 ^ w

-- spec: types.literal.range
def value (m : Nat) (neg : Bool) : Int := if neg then -(m : Int) else m

/-- An operator condition in addition to the mathematical range is necessary
even for zero. The signed minimum is included. -/
-- spec: types.primitive types.literal.range ops.int.neg
theorem accepts (h : Format t n s w) (m : Nat) (neg : Bool) :
    literalFits n m neg t = true ↔
      (neg = true → s = true) ∧ InRange s w (value m neg) := by
  have pos (k : Nat) : 0 < (2 : Nat) ^ k := Nat.pow_pos (by decide)
  have cast (k : Nat) : (2 : Int) ^ k = ↑((2 : Nat) ^ k) := by simp
  have hp := pos (w - 1)
  obtain ⟨hs, hw⟩ := layout h
  unfold literalFits
  rw [hs, hw]
  cases s <;> cases neg <;>
    simp only [value, InRange, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq, cast, Bool.not_true, Bool.not_false, Bool.and_eq_true] <;>
    simp only [true_implies, false_implies, true_and, false_and]
  · exact ⟨fun h => ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h⟩, fun h => Int.ofNat_lt.mp h.2⟩
  all_goals omega

/-- This is exactly the condition at the body checker's P0207 reporting site.
An unsigned minus is diagnosed separately at the operator. -/
-- spec: types.literal.range ops.int.neg
theorem rangeError (h : Format t n s w) (m : Nat) (neg : Bool) :
    literalRangeError n m neg t = true ↔
      (neg = true → s = true) ∧ ¬ InRange s w (value m neg) := by
  simp only [literalRangeError, (layout h).1, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, accepts h]
  cases neg <;> cases s <;> simp

structure Input where
  target : Nat
  name : String
  magnitude : Nat
  negative : Bool
  resolved : ∃ s w, Format target name s w

-- spec: types.primitive types.literal.range ops.int.neg
def Valid (x : Input) : Prop :=
  ∃ s w, Format x.target x.name s w ∧ (x.negative = true → s = true) ∧
    InRange s w (value x.magnitude x.negative)

-- spec: types.primitive types.literal.range ops.int.neg
theorem correct (x : Input) :
    literalFits x.name x.magnitude x.negative x.target = true ↔ Valid x := by
  constructor
  · obtain ⟨s, w, h⟩ := x.resolved
    exact fun ok => ⟨s, w, h, (accepts h ..).mp ok⟩
  · rintro ⟨s, w, h, ok⟩
    exact (accepts h ..).mpr ok

/-- This decision does not choose a diagnostic. The body-specific range
diagnostic is justified independently by `rangeError`. -/
-- spec: types.primitive types.literal.range ops.int.neg
def stage : Stage Input Unit Unit :=
  Stage.ofDecision
    (fun x => if literalFits x.name x.magnitude x.negative x.target then .ok () else .error ())
    (fun x _ => Valid x)
    (by intro x o; cases o; rw [← correct]; split <;> simp_all)

#guard literalFits "i8" 128 true
#guard !literalFits "i8" 128 false
#guard !literalFits "u32" 0 true
#guard !literalRangeError "u32" 0 true 64
#guard literalRangeError "isize" (2^31 + 1) true 32
#guard !literalRangeError "isize" (2^31 + 1) true 64

end Reference.Validity.Integer
