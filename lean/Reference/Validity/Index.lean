import Proverb.CoreSpec.Run

/-! Element and range projections after evaluation of base and operands.
The element size is supplied by layout. The logical obligations are on
natural numbers and do not depend on the machine's offset calculation. -/
namespace Reference.Validity.Index
open Proverb.CoreSpec Proverb.CoreSpec.Run

-- spec: core.check.element core.check.len
inductive Sequence (U : Kernel.Ty) (n : Nat) : Kernel.Ty → Option Nat → Prop where
  | array : Sequence U n (.array U (.lit n)) none
  | slice : Sequence U n (.slice U) (some n)

variable {P : Kernel.Program} {T U : Kernel.Ty} {len : Option Nat} {n stride : Nat}

-- spec: core.check.len core.dyn.steps
theorem length (base : Sequence U n T len) (l : Loc) (heap : Heap) :
    lengthOf (.at l T len) heap = .ok ([.int n], heap) := by
  cases base <;> rfl

-- spec: core.check.len core.dyn.steps
theorem str_length (l : Loc) (n : Nat) (heap : Heap) :
    lengthOf (.at l .str (some n)) heap = .ok ([.int n], heap) := by rfl

-- spec: core.check.element core.dyn.steps ops.by.ops ops.by.prop
theorem element (base : Sequence U n T len) (layout : size P U = .ok stride)
    (l : Loc) (i : Nat) (heap : Heap) :
    elementAt P l T len i heap =
      if i < n then .ok (.at ⟨l.block, l.off + i * stride⟩ U none, heap)
      else .error (.stuck "an element out of bounds") := by
  have run : elementAt P l T len i =
      (do
        if i ≥ n then stuck "an element out of bounds"
        let s ← sizeM P U
        pure (.at ⟨l.block, l.off + i * s⟩ U none)) := by cases base <;> rfl
  rw [run]
  simp only [sizeM, layout]
  split <;> rename_i h
  · rw [ite_eq_right (show ¬i < n by omega)]; rfl
  · rw [ite_eq_left (show i < n by omega)]; rfl

-- spec: core.check.element core.dyn.steps
theorem range (base : Sequence U n T len) (layout : size P U = .ok stride)
    (l : Loc) (a b : Nat) (heap : Heap) :
    rangeAt P l T len a b heap =
      if a ≤ b ∧ b ≤ n then .ok (.at ⟨l.block, l.off + a * stride⟩ (.slice U) (some (b - a)), heap)
      else .error (.stuck "a range out of bounds") := by
  have run : rangeAt P l T len a b =
      (do
        if a > b || b > n then stuck "a range out of bounds"
        let s ← sizeM P U
        pure (.at ⟨l.block, l.off + a * s⟩ (.slice U) (some (b - a)))) := by cases base <;> rfl
  rw [run]
  simp only [sizeM, layout, Bool.or_eq_true, decide_eq_true_eq]
  split <;> rename_i h
  · rw [ite_eq_right (show ¬ (a ≤ b ∧ b ≤ n) by omega)]; rfl
  · rw [ite_eq_left (show a ≤ b ∧ b ≤ n by omega)]; rfl

/-- The source notation supplies a pair of half-open Core bounds and
a proposition. The inclusive upper endpoint is incremented in Nat. A
full range is unconditional and needs no proof slot. -/
-- spec: ops.by.ops ops.by.prop core.check.element
inductive Endpoints (n : Nat) : Nat → Nat → Prop → Prop where
  | between (a b : Nat) : Endpoints n a b (a ≤ b ∧ b ≤ n)
  | inclusive (a b : Nat) : Endpoints n a (b + 1) (a ≤ b + 1 ∧ b < n)
  | until (b : Nat) : Endpoints n 0 b (b ≤ n)
  | suffix (a : Nat) : Endpoints n a n (a ≤ n)
  | all : Endpoints n 0 n True

variable {a b : Nat} {Q : Prop}

-- spec: ops.by.ops ops.by.prop core.check.element
theorem endpoints_iff (ends : Endpoints n a b Q) : Q ↔ a ≤ b ∧ b ≤ n := by
  cases ends <;> simp <;> omega

-- spec: ops.by.ops ops.by.prop core.check.element core.dyn.steps
theorem projection_iff (base : Sequence U n T len) (layout : size P U = .ok stride)
    (ends : Endpoints n a b Q) (l : Loc) (heap : Heap) :
    rangeAt P l T len a b heap =
      .ok (.at ⟨l.block, l.off + a * stride⟩ (.slice U) (some (b - a)), heap) ↔ Q := by
  rw [range base layout, endpoints_iff ends]
  split <;> simp_all

/-- The upper bound fits even when obtained by incrementing the
inclusive endpoint. The composed length read observes the difference. -/
-- spec: core.check.len core.dyn.steps
theorem projected_length (base : Sequence U n T len) (layout : size P U = .ok stride)
    (ends : Endpoints n a b Q) (ok : Q) {w : Nat} (fits : n < 2 ^ w)
    (l : Loc) (heap : Heap) :
    b - a ≤ b ∧ b < 2 ^ w ∧
    (rangeAt P l T len a b >>= lengthOf) heap = .ok ([.int (b - a)], heap) := by
  have right := ((endpoints_iff ends).mp ok).2
  refine ⟨Nat.sub_le _ _, Nat.lt_of_le_of_lt right fits, ?_⟩
  have run := (projection_iff base layout ends l heap).mpr ok
  change (rangeAt P l T len a b heap >>= fun entry => lengthOf entry.1 entry.2) = _
  rw [run, ← Int.ofNat_sub ((endpoints_iff ends).mp ok).1]
  rfl

/-- A joint model of the source obligation, the Core bounds and the
runtime projection on an already evaluated array or slice. The Boolean
is an explicit interpretation of all three judgments. -/
-- spec: ops.by.prop core.check.element core.dyn.steps
theorem bounds_model (n a b : Nat) :
    ∃ accepted : Bool,
      (accepted = true ↔ a ≤ b ∧ b ≤ n) ∧
      (∀ Q : Prop, Endpoints n a b Q → (accepted = true ↔ Q)) ∧
      (∀ {P : Kernel.Program} {U T : Kernel.Ty} {len stride},
        Sequence U n T len → size P U = .ok stride → ∀ l heap,
        rangeAt P l T len a b heap =
        if accepted then .ok (.at ⟨l.block, l.off + a * stride⟩ (.slice U) (some (b - a)), heap)
        else .error (.stuck "a range out of bounds")) := by
  refine ⟨decide (a ≤ b ∧ b ≤ n), decide_eq_true_iff, ?_, ?_⟩
  · intro Q form
    exact decide_eq_true_iff.trans (endpoints_iff form).symm
  · intro P U T len stride base layout l heap
    simpa only [decide_eq_true_eq] using range base layout l a b heap

/-- Distinct range spellings with the same normalized endpoints always
agree on admission. Neither spelling is designated the authority. -/
-- spec: ops.by.prop core.check.element
theorem overlap {Q₁ Q₂ : Prop} (first : Endpoints n a b Q₁) (second : Endpoints n a b Q₂) :
    Q₁ ↔ Q₂ := (endpoints_iff first).trans (endpoints_iff second).symm

/-- For every length there are overlapping spellings on both sides of
the boundary: the entire prefix, and a prefix one past the end. -/
-- spec: ops.by.prop core.check.element
theorem overlap_witnesses (n : Nat) :
    (Endpoints n 0 n True ∧ Endpoints n 0 n (n ≤ n) ∧ n ≤ n) ∧
    (Endpoints n 0 (n + 1) (0 ≤ n + 1 ∧ n + 1 ≤ n) ∧
      Endpoints n 0 (n + 1) (n + 1 ≤ n) ∧ ¬ (n + 1 ≤ n)) :=
  ⟨⟨.all, .until n, Nat.le_refl n⟩,
   ⟨.between 0 (n + 1), .until (n + 1), by omega⟩⟩

end Reference.Validity.Index
