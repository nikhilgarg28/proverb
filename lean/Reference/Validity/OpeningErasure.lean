import Reference.Validity.ProofInputs

/-! Erasure at the boundary where the remaining runtime structure
is already fixed. A leaf may carry any instruction, layout or slot.
Application retains the ordered children of each node. Insertions of
opening annotations at any depth leave this entire tree unchanged. -/
namespace Reference.Validity.OpeningErasure
open OpeningRecord NameGrant

-- spec: logic.unfold.dependencies
inductive Note where
  | opening (application : Request)
  | certificate (proof : Receipt)
  | grant (name : Grant)

-- spec: logic.unfold.dependencies
inductive Runtime (A : Type) where
  | atom (x : A)
  | pair (l r : Runtime A)

-- spec: logic.unfold.dependencies
inductive Program (A : Type) where
  | atom (x : A)
  | pair (l r : Program A)
  | marked (note : Note) (rest : Program A)

variable {A : Type}

-- spec: logic.unfold.dependencies
inductive Annotates : Runtime A → Program A → Prop where
  | atom : Annotates (.atom x) (.atom x)
  | pair : Annotates l x → Annotates r y → Annotates (.pair l r) (.pair x y)
  | mark : Annotates r p → Annotates r (.marked n p)

-- spec: logic.unfold.dependencies
def erase : Program A → Runtime A
  | .atom x => .atom x
  | .pair l r => .pair (erase l) (erase r)
  | .marked _ p => erase p

-- spec: logic.unfold.dependencies
theorem erased (p : Program A) (r : Runtime A) : erase p = r ↔ Annotates r p := by
  constructor
  · rintro rfl
    induction p with
    | atom => exact .atom
    | pair _ _ l r => exact .pair l r
    | marked _ _ ih => exact .mark ih
  · intro h
    induction h with
    | atom => rfl
    | pair _ _ l r => rw [erase,l,r]
    | mark _ ih => exact ih

-- spec: logic.unfold.dependencies
def stage (A : Type) : Stage (Program A) (Runtime A) Empty :=
  ⟨fun p r => Annotates r p,fun _ _ => False,fun p => .ok (erase p),
    fun p r => by simp only [Except.ok.injEq,erased],fun _ e => nomatch e⟩

-- spec: logic.unfold.dependencies
theorem invariant (r : Runtime A) (p q : Program A)
    (left : Annotates r p) (right : Annotates r q) :
    erase p = erase q := ((erased ..).mpr left).trans ((erased ..).mpr right).symm

-- spec: logic.unfold.dependencies logic.unfold.application
theorem certified (c : OpeningAccess.Caller) (r : Request) (o : Receipt)
    (ok : issue c r = .ok o) (p : Program A) :
    Valid c r o ∧ erase (.marked (.opening r) (.marked (.certificate o) p)) = erase p :=
  ⟨(recorded ..).mp ok,rfl⟩

end Reference.Validity.OpeningErasure
