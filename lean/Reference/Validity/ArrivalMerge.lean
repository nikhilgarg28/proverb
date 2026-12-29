import Reference.Validity.ArrivalShape

/-! Classify any number of paths reaching a single place. A legal split
is normalized to moved on every path before the continuation. Illegally
abandoning a linear value differs from a shape mismatch. -/
namespace Reference.Validity.ArrivalMerge
open ArrivalShape ScopeEnd

-- spec: values.open.join
inductive Error where
  | disagreement | linear

-- spec: values.open.join
structure Policy where
  home : Home
  duty : Duty

-- spec: values.open.join
def uniform : List Shape → Option Shape
  | [] => none
  | a :: xs => if xs.all (equal a) then some a else none

-- spec: values.open.join
theorem uniform_iff (xs : List Shape) (s : Shape) : uniform xs = some s ↔ Same xs s := by
  cases xs with
  | nil => simp [uniform,Same]
  | cons a xs =>
    rw [uniform]
    have guard : ∀ b : Bool, (if b then some a else none) = some s ↔ b = true ∧ a = s := by
      intro b; cases b <;> simp
    rw [guard]
    simp only [Same,List.all_eq_true,identical,List.forall_mem_cons,
      List.cons_ne_nil,ne_eq,not_false_eq_true,true_and]
    exact ⟨fun ⟨m,e⟩ => ⟨e,fun b j => (m b j).symm.trans e⟩,
      fun ⟨e,m⟩ => ⟨fun b j => e.trans (m b j).symm,e⟩⟩

variable (p : Policy)

-- spec: values.open.join
def CanSplit (xs : List Shape) := Mixed xs ∧ p.home = .freeLocal

-- spec: values.open.join
def Rule (xs : List Shape) (out : Option Shape) :=
  (xs = [] ∧ out = none) ∨
  (∃ s, Same xs s ∧ out = some s) ∨
  (CanSplit p xs ∧ p.duty ≠ .linear ∧ out = some .moved)

-- spec: values.open.join
def Reject (xs : List Shape) : Error → Prop
  | .disagreement => xs ≠ [] ∧ (∀ s, ¬ Same xs s) ∧ ¬ CanSplit p xs
  | .linear => CanSplit p xs ∧ p.duty = .linear

-- spec: values.open.join
def merge (xs : List Shape) : Except Error (Option Shape) :=
  if xs.isEmpty then .ok none
  else if mixed xs && decide (p.home = .freeLocal) then
    if p.duty = .linear then .error .linear else .ok (some .moved)
  else match uniform xs with
    | some s => .ok (some s)
    | none => .error .disagreement

-- spec: values.open.join
theorem merged (xs : List Shape) (out : Option Shape) :
    merge p xs = .ok out ↔ Rule p xs out := by
  by_cases z : xs = []
  · subst xs
    simp [Rule,merge,CanSplit,Mixed,Same,eq_comm]
  rw [merge,ite_eq_right (by simpa using z)]
  have can : (mixed xs && decide (p.home = .freeLocal)) = true ↔ CanSplit p xs := by
    rw [Bool.and_eq_true,decide_eq_true_eq,split_iff]; rfl
  simp only [Rule,z,false_and,false_or,← uniform_iff]
  split
  · next yes =>
    have m := can.mp yes
    have no : ¬ ∃ s, uniform xs = some s ∧ out = some s :=
      fun ⟨_,e,_⟩ => disjoint ((uniform_iff ..).mp e) m.1
    rw [or_iff_right no,and_iff_right m]
    split
    · next eq => simp [eq]
    · next ne => simp [ne,eq_comm]
  · next bad =>
    have n : ¬CanSplit p xs := mt can.mpr bad
    cases u : uniform xs <;> simp [n,eq_comm]

-- spec: values.open.join
theorem rejected (xs : List Shape) (e : Error) :
    merge p xs = .error e ↔ Reject p xs e := by
  by_cases z : xs = []
  · subst xs; cases e <;> simp [merge,Reject,CanSplit,Mixed]
  rw [merge,ite_eq_right (by simpa using z)]
  have can : (mixed xs && decide (p.home = .freeLocal)) = true ↔ CanSplit p xs := by
    rw [Bool.and_eq_true,decide_eq_true_eq,split_iff]; rfl
  split
  · next yes =>
    have m := can.mp yes
    split
    · next eq => cases e <;> simp [Reject,m,eq]
    · next ne => cases e <;> simp [Reject,m,ne]
  · next bad =>
    have n : ¬CanSplit p xs := mt can.mpr bad
    cases u : uniform xs <;> cases e <;> simp [Reject,n,z,← uniform_iff,u]

-- spec: values.open.join
def stage : Stage (List Shape) (Option Shape) Error :=
  ⟨Rule p,Reject p,merge p,merged p,rejected p⟩

end Reference.Validity.ArrivalMerge
