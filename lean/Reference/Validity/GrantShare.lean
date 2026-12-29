import Reference.Validity.StakeAsset
import Reference.Validity.StakeHistory
import Reference.Validity.StakeBoundary

/-! The ledger at a chosen charter. The holder's list comes from ownership checking and contains the positions available to this holder. Slot numbers are relative to the current pool. Looking up a share does not search the pool by its stake or decide equality on the carrier. -/
namespace Reference.Validity.GrantShare
open Proverb StakeAsset StakeStore
variable {R : Type}

-- spec: perm.deed
structure Share (R : Type) where
  asset : Asset
  stake : R

-- spec: perm.deed
structure Slot where
  asset : Asset
  position : Nat
  deriving DecidableEq

-- spec: perm.deed
structure Context (R : Type) where
  id : Nat
  classes : Classes
  store : State R
  held : List Slot

variable (c : Context R)

-- spec: perm.deed perm.asset
def Owns (p : Slot) (u : Share R) :=
  Eligible c.classes c.id ∧ p.asset.carrier = c.id ∧ p ∈ c.held ∧
  u.asset = p.asset ∧ (c.store.pool p.asset.name)[p.position]? = some u.stake

-- spec: perm.deed perm.asset
def read (p : Slot) : Except Unit (Share R) := do
  let _ ← StakeAsset.check c.classes (.pass c.id p.asset)
  if p ∈ c.held then
    match (c.store.pool p.asset.name)[p.position]? with
    | none => .error ()
    | some stake => .ok ⟨p.asset,stake⟩
  else .error ()

-- spec: perm.deed perm.asset
theorem read_iff (p : Slot) (s : Share R) : read c p = .ok s ↔ Owns c p s := by
  obtain ⟨⟨id,name⟩,pos⟩ := p
  obtain ⟨asset,v⟩ := s
  simp only [read,bind_ok,StakeAsset.checked,Owns]
  constructor
  · rintro ⟨_,gate,rest⟩
    cases gate with
    | pass ok =>
      split at rest
      · rename_i mem
        split at rest
        · cases rest
        · rename_i found
          cases rest
          exact ⟨ok,rfl,mem,rfl,found⟩
      · cases rest
  · rintro ⟨ok,eq,mem,rfl,found⟩
    change id = c.id at eq
    subst id
    refine ⟨_,.pass ok,?_⟩
    rw [ite_eq_left mem,found]

-- spec: perm.deed
def stage := Stage.ofDecision (read c) (Owns c) (read_iff c)

-- spec: perm.deed
theorem holding (s : Share R) :
    (∃ p, Owns c p s) ↔
    Eligible c.classes c.id ∧ s.asset.carrier = c.id ∧
      ∃ i, Slot.mk s.asset i ∈ c.held ∧ (c.store.pool s.asset.name)[i]? = some s.stake := by
  constructor
  · rintro ⟨⟨a,i⟩,e,t,h,eq,m⟩
    change s.asset = a at eq
    subst a
    exact ⟨e,t,i,h,m⟩
  · rintro ⟨e,t,i,h,m⟩
    exact ⟨⟨_,i⟩,e,t,h,rfl,m⟩

-- spec: perm.deed
theorem no_access (p : Slot) (missing : p ∉ c.held) : (stage c).check p = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,_,_,mem,_⟩ => missing mem

-- spec: perm.deed perm.asset
theorem fixed (p : Slot) (bad : p.asset.carrier ≠ c.id) : (stage c).check p = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,_,eq,_⟩ => bad eq

variable [Charter R]

-- spec: perm.deed perm.define perm.rules perm.invariant
theorem entitled (safe : Safe c.store) (p : Slot) (s : Share R) (ok : Owns c p s) :
    s.asset.name < c.store.next ∧
    StakeCertificate.Permitted c.store (.validate ⟨s.asset.name,p.position⟩)
      ⟨c.store,.validated s.stake⟩ ∧ Charter.valid s.stake := by
  rw [ok.2.2.2.1]
  have present := ok.2.2.2.2
  exact ⟨issued safe.1 present,StakeHistory.inspect safe present⟩

end Reference.Validity.GrantShare
