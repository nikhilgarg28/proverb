import Reference.Validity.ElideClass

/-! Resolved ABI leaves carry identity through compaction. Parameters include the receiver. Nested references in aggregates are stored leaves. An ordinary direct argument and a needs entry have the special reference convention. Results include gives. -/
namespace Reference.Validity.ElideSlots
open ElideClass

-- spec: erase.phantom
inductive Mode where
  | value | shared | mutable
  deriving DecidableEq

-- spec: erase.phantom
structure Slot where
  id : Nat
  mode : Mode
  part : Part
  deriving DecidableEq

-- spec: erase.phantom
inductive Role where
  | argument | stored
  deriving DecidableEq

-- spec: erase.phantom
def Absent (r : Role) (s : Slot) :=
  Phantom s.part ∧ (s.mode = .value ∨ r = .argument)

-- spec: erase.phantom
def skip (r : Role) (s : Slot) :=
  ghost s.part && (decide (s.mode = .value) || decide (r = .argument))

-- spec: erase.phantom
theorem skipped (r : Role) (s : Slot) : skip r s = true ↔ Absent r s := by
  simp [Absent,skip,classified]

-- spec: erase.phantom
theorem pointer (ref : m ≠ .value) (ph : Phantom t) :
    skip .argument ⟨i,m,t⟩ = true ∧ skip .stored ⟨i,m,t⟩ = false := by
  simp [skip,ref,(classified t).mpr ph]

-- spec: erase.phantom
def project (r : Role) (xs : List Slot) := xs.filter (fun s => !skip r s)

-- spec: erase.phantom
inductive Projects (r : Role) : List Slot → List Slot → Prop where
  | nil : Projects r [] []
  | remove : Absent r s → Projects r xs ys → Projects r (s::xs) ys
  | retain : ¬ Absent r s → Projects r xs ys → Projects r (s::xs) (s::ys)

-- spec: erase.phantom
theorem projected (r : Role) (xs ys : List Slot) :
    project r xs = ys ↔ Projects r xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons s xs ih =>
      cases h : skip r s
      · simpa [project,h] using Projects.retain (s := s) (by rw [← skipped,h]; decide) ih
      · simpa [project,h] using Projects.remove ((skipped ..).mp h) ih
  · intro h
    induction h with
    | nil => rfl
    | remove a _ ih => simp [project] at ih; simp [project,(skipped ..).mpr a,ih]
    | retain a _ ih =>
      rw [← skipped] at a
      simp [project] at ih
      simp [project,a,ih]

-- spec: erase.phantom
theorem passes (r : Role) (xs ys : List Slot) (ok : Projects r xs ys) (s : Slot) :
    s ∈ ys ↔ s ∈ xs ∧ ¬ Absent r s := by
  rw [← (projected ..).mpr ok]
  simp [project,← skipped]

-- spec: erase.phantom
theorem append (r : Role) (xs ys : List Slot) :
    project r (xs ++ ys) = project r xs ++ project r ys := List.filter_append xs ys

-- spec: fn.erase erase.phantom
structure Header where
  params : List Slot
  needs : List Slot
  results : List Slot
  gives : List Slot

-- spec: fn.erase erase.phantom
structure Shape where
  inputs : List Slot
  outputs : List Slot

-- spec: fn.erase erase.phantom
def lower (h : Header) : Shape :=
  ⟨project .argument (h.params ++ h.needs),project .stored (h.results ++ h.gives)⟩

-- spec: fn.erase erase.phantom
def Layout (h : Header) (s : Shape) :=
  Projects .argument (h.params ++ h.needs) s.inputs ∧
    Projects .stored (h.results ++ h.gives) s.outputs

-- spec: fn.erase erase.phantom
def stage : Stage Header Shape Empty where
  check h := .ok (lower h)
  valid := Layout
  rejects _ _ := False
  accepts h s := by cases s; simp [Layout,lower,← projected]
  errors _ e := nomatch e

-- spec: fn.erase erase.phantom
def Invisible (h : Header) :=
  (∀ s ∈ h.params ++ h.needs, Absent .argument s) ∧
  (∀ s ∈ h.results ++ h.gives, Absent .stored s)

-- spec: fn.erase erase.phantom
def eligible (h : Header) := (lower h).inputs.isEmpty && (lower h).outputs.isEmpty

-- spec: fn.erase erase.phantom
theorem empty (r : Role) (xs : List Slot) :
    project r xs = [] ↔ ∀ s ∈ xs, Absent r s := by
  constructor
  · intro h s m
    apply (skipped ..).mp
    cases b : skip r s with
    | true => rfl
    | false =>
      have kept : s ∈ project r xs := List.mem_filter.mpr ⟨m,by simp [b]⟩
      rw [h] at kept
      cases kept
  · intro h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have b := (skipped ..).mpr (h x (.head _))
      have tail := ih fun s m => h s (.tail _ m)
      unfold project
      rw [List.filter_cons]
      exact (ite_eq_right (by simp [b])).trans tail

-- spec: fn.erase erase.phantom
theorem signature (h : Header) : eligible h = true ↔ Invisible h := by
  simp [eligible,Invisible,lower,empty]

-- spec: fn.erase erase.phantom
theorem vanished (h : Header) :
    stage.check h = .ok ⟨[],[]⟩ ↔ Invisible h := by
  rw [Stage.accepts]
  simp [stage,Layout,← projected,empty,Invisible]

end Reference.Validity.ElideSlots
