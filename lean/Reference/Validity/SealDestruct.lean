import Reference.Validity.SealOrigin

/-! Connect the seal gate to ordinary ownership. The operand's
place judgment supplies ownership. The Core visibility check supplies
permission to take the struct apart. The outer linear ticket disappears
on destruction. All field obligations remain. -/
namespace Reference.Validity.SealDestruct
open OpeningAccess SealLayout SealBoundary LinearHome

variable (s : Schema) (site : Home)

-- spec: perm.struct
def rights (own : Bool) : LinearHome.Access :=
  ⟨own,true,match verify s ⟨site,.destruct⟩ with | .ok _ => true | .error _ => false⟩

-- spec: perm.struct
theorem granted (ok : Sealed s) (own : Bool) :
    CanOpen (rights s site own) ↔ own = true ∧ Descendant s.home site := by
  simp only [CanOpen,rights,true_and]
  cases t : verify s ⟨site,.destruct⟩ with
  | error =>
    have no : ¬ Descendant s.home site := by
      intro h
      have permit : Allowed s ⟨site,.destruct⟩ .destruct :=
        (SealAgreement.core_iff ok _ _).mpr ⟨fun _ => h,rfl⟩
      cases t.symm.trans ((verified ..).mpr permit)
    simp [no]
  | ok a =>
    have yes : Descendant s.home site :=
      ((SealAgreement.core_iff ok _ _).mp ((verified ..).mp t)).1 trivial
    simp [yes]

-- spec: perm.struct
theorem fields {F : Type} (ok : Sealed s) (own : Bool) (p out : Place F) :
    (LinearHome.stage F (rights s site own)).check p = .ok out ↔
      own = true ∧ Descendant s.home site ∧
      ∃ b, p = .whole b ∧ out = .opened ⟨none,b.fields⟩ := by
  rw [Stage.accepts]
  change Opens _ _ _ ↔ _
  rw [Opens,granted _ _ ok,and_assoc]

-- spec: perm.struct
theorem authority {F : Type} (ok : Sealed s) (v : Bundle F) :
    (LinearHome.stage F (rights s site true)).check (.whole v) = .ok (.opened ⟨none,v.fields⟩) ↔
      (core s).check ⟨site,.destruct⟩ = .ok .destruct := by
  rw [fields s site ok,Stage.accepts]
  constructor
  · exact fun h => (SealAgreement.core_iff ok _ _).mpr ⟨fun _ => h.2.1,rfl⟩
  · exact fun h => ⟨rfl,((SealAgreement.core_iff ok _ _).mp h).1 trivial,v,rfl,rfl⟩

end Reference.Validity.SealDestruct
