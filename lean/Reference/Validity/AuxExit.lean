import Reference.Validity.AuxRights
import Reference.Validity.PeriodFlow

/-! Check the permission store at the point of the exit calls. A place has a normalized permission type and an available mode. Body results live in the slot for the component, even where two components have the same period. A missing or wrongly typed place cannot be replaced by a different one found by a second search. -/
namespace Reference.Validity.AuxExit
open AuxLookup BorrowSearch UnitOperand

-- spec: ops.using.needs elab.hold
structure Store where
  place : Nat → Option (Nat × Borrow)
  body : Nat → Option Nat

-- spec: ops.using.needs elab.hold
def Ready (s : Store) (b : Binding) :=
  ∃ k, s.place b.place = some (b.need.key,k) ∧ (b.need.kind = .shared ∨ k = .exclusive)

-- spec: ops.using.needs elab.hold
def ready (s : Store) (b : Binding) : Bool :=
  match s.place b.place with
  | none => false
  | some (n,k) => decide (n = b.need.key ∧ (b.need.kind = .shared ∨ k = .exclusive))

-- spec: ops.using.needs elab.hold
theorem access (s : Store) (b : Binding) : ready s b = true ↔ Ready s b := by
  unfold Ready ready
  rcases s.place b.place with _ | ⟨n,k⟩ <;> simp
  exact ⟨fun h => ⟨k,⟨h.1,rfl⟩,h.2⟩,by rintro ⟨_,⟨eq,rfl⟩,h⟩; exact ⟨eq,h⟩⟩

-- spec: ops.using.needs elab.hold
def Due (s : Store) (item : Selection × Nat) :=
  (∀ b ∈ item.1.loans, Ready s b) ∧
  (∀ t, item.1.types.body = some t → s.body item.2 = some t)

-- spec: ops.using.needs elab.hold
def present (s : Store) (item : Selection × Nat) : Bool :=
  item.1.loans.all (ready s) &&
    match item.1.types.body with
    | none => true
    | some t => decide (s.body item.2 = some t)

-- spec: ops.using.needs elab.hold
theorem supplied (s : Store) (item : Selection × Nat) : present s item = true ↔ Due s item := by
  unfold present Due
  cases item.1.types.body <;> simp [List.all_eq_true,access]

-- spec: ops.using.needs elab.hold
def Valid (s : Store) (os exits : List Selection) :=
  (∀ x ∈ os.zipIdx, Due s x) ∧ exits = os.reverse

-- spec: ops.using.needs elab.hold
def pay (s : Store) (os : List Selection) : Except Unit (List Selection) :=
  if os.zipIdx.all (present s) then .ok os.reverse else .error ()

-- spec: ops.using.needs elab.hold
theorem paid (s : Store) (os exits : List Selection) :
    pay s os = .ok exits ↔ Valid s os exits := by
  simp only [pay,guard_success,List.all_eq_true,supplied,Except.ok.injEq,Valid]
  rw [eq_comm (a := exits)]

-- spec: ops.using.needs elab.hold
def stage (s : Store) := Stage.ofDecision (pay s) (Valid s) (paid s)

-- spec: ops.using.needs elab.hold
theorem all (h : Valid s os xs) (m : os[i]? = some o) :
    (∀ b ∈ o.loans, Ready s b) ∧ (∀ t, o.types.body = some t → s.body i = some t) :=
  h.1 (o,i) (by simpa using List.mem_zipIdx_iff_getElem?.mpr m)

-- spec: ops.using.needs elab.hold
theorem same (h : Valid s os xs) (m : b ∈ AuxRights.loans os) :
    Ready s b ∧ b ∈ AuxRights.loans xs := by
  obtain ⟨o,mem,part⟩ := List.mem_flatMap.mp m
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨(all h index).1 _ part,List.mem_flatMap.mpr ⟨o,h.2.symm ▸ List.mem_reverse.mpr mem,part⟩⟩

-- spec: ops.using.needs elab.hold
theorem missing {s : Store} (m : b ∈ AuxRights.loans os) (lost : s.place b.place = none) :
    (stage s).check os = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h⟩
  obtain ⟨_,a,_⟩ := (same h m).1
  rw [lost] at a
  cases a

-- spec: ops.using.needs elab.hold
theorem lost_body {s : Store} {os : List Selection} (m : os[i]? = some o) (given : o.types.body = some t)
    (lost : s.body i ≠ some t) : (stage s).check os = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h⟩
  exact lost ((all h m).2 _ given)

end Reference.Validity.AuxExit
