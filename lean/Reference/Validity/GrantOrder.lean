import Reference.Validity.GrantTransfer

/-! The definition sites retain their source order in the output even when a different site is processed first. The same declarative pair relation specifies both schedules, including the remaining available holdings. -/
namespace Reference.Validity.GrantOrder
open GrantFamily GrantBundle GrantTransfer
variable {R : Nat → Type} (w : World R)

-- spec: perm.define
structure Result (R : Nat → Type) where
  first : List (Value R)
  second : List (Value R)
  after : World R

-- spec: perm.define
def Valid (r : Request × Request) (o : Result R) :=
  GrantBundle.Valid w r.1 o.first ∧ GrantBundle.Valid (remaining w r.1) r.2 o.second ∧
    remaining (remaining w r.1) r.2 = o.after

-- spec: perm.define
def forward (r : Request × Request) : Except Unit (Result R) := do
  let x ← pack w r.1
  let mid := remaining w r.1
  let y ← pack mid r.2
  .ok ⟨x,y,remaining mid r.2⟩

-- spec: perm.define
def backward (r : Request × Request) : Except Unit (Result R) := do
  let y ← pack w r.2
  let mid := remaining w r.2
  let x ← pack mid r.1
  .ok ⟨x,y,remaining mid r.1⟩

-- spec: perm.define
theorem direct (r : Request × Request) (o : Result R) :
    forward w r = .ok o ↔ Valid w r o := by
  cases o
  simp only [forward,bind_ok,packed,Except.ok.injEq,Result.mk.injEq,Valid]
  constructor
  · rintro ⟨_,a,_,b,rfl,rfl,rfl⟩
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,eq⟩
    exact ⟨_,a,_,b,rfl,rfl,eq⟩

-- spec: perm.define
theorem reverse (r : Request × Request) (o : Result R) :
    backward w r = .ok o ↔ Valid w r o := by
  cases o
  simp only [backward,bind_ok,packed,Except.ok.injEq,Result.mk.injEq,Valid]
  rw [← and_assoc,both w r.1 r.2,commute w r.1 r.2]
  constructor
  · rintro ⟨_,a,_,b,rfl,rfl,rfl⟩
    exact ⟨⟨a,b⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,eq⟩
    exact ⟨_,a,_,b,rfl,rfl,eq⟩

-- spec: perm.define
def left := Stage.ofDecision (forward w) (Valid w) (direct w)

-- spec: perm.define
def right := Stage.ofDecision (backward w) (Valid w) (reverse w)

-- spec: perm.define perm.deed
theorem same (r : Request × Request) : (left w).check r = (right w).check r := by
  cases h : (left w).check r with
  | ok o => exact (((right w).accepts ..).mpr (((left w).accepts ..).mp h)).symm
  | error e => exact (((right w).errors ..).mpr (((left w).errors ..).mp h)).symm

-- spec: perm.define perm.deed
theorem overlap (x y : Request) (p : GrantShare.Slot) (a : p ∈ x.positions)
    (b : p ∈ y.positions) :
    (left w).check (x,y) = .error () ∧ (right w).check (x,y) = .error () := by
  have bad : (left w).check (x,y) = .error () := by
    rw [Stage.errors]
    exact fun ⟨o,_,h,_⟩ => ((separate w x y o.second).mp h).2 p b a
  exact ⟨bad,(same w _).symm.trans bad⟩

end Reference.Validity.GrantOrder
