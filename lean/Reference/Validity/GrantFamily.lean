import Reference.Validity.GrantLibrary

/-! Interpret share leaves from different charters in the same definition. The carrier identity selects the type of its stakes. All charter evidence and validity assumptions are needed only for eligible carriers. -/
namespace Reference.Validity.GrantFamily
open Proverb GrantShare
variable {R : Nat → Type}

-- spec: perm.define perm.deed
structure World (R : Nat → Type) where
  classes : StakeAsset.Classes
  law : (c : Nat) → StakeAsset.Eligible classes c → Charter (R c)
  stores : (c : Nat) → StakeStore.State (R c)
  held : List Slot

-- spec: perm.define perm.deed
structure Value (R : Nat → Type) where
  key : StakeAsset.Asset
  stake : R key.carrier

variable (w : World R)

-- spec: perm.define perm.deed
def context (k : Nat) : Context (R k) := ⟨k,w.classes,w.stores k,w.held⟩

-- spec: perm.define perm.deed
def Owns (p : Slot) (v : Value R) :=
  ∃ a : R p.asset.carrier,
    GrantShare.Owns (context w p.asset.carrier) p ⟨p.asset,a⟩ ∧
    v = ⟨p.asset,a⟩

-- spec: perm.define perm.deed
def read (p : Slot) : Except Unit (Value R) := do
  let v ← GrantShare.read (context w p.asset.carrier) p
  .ok ⟨p.asset,v.stake⟩

-- spec: perm.define perm.deed
theorem fetched (p : Slot) (v : Value R) : read w p = .ok v ↔ Owns w p v := by
  simp only [read,bind_ok,GrantShare.read_iff,Except.ok.injEq,Owns]
  constructor
  · rintro ⟨⟨a,x⟩,ok,rfl⟩
    have eq : a = p.asset := ok.2.2.2.1
    subst a
    exact ⟨x,ok,rfl⟩
  · rintro ⟨x,ok,rfl⟩
    exact ⟨_,ok,rfl⟩

-- spec: perm.define perm.deed
def stage := Stage.ofDecision (read w) (Owns w) (fetched w)

-- spec: perm.define perm.deed perm.asset
theorem indexed (a : Owns w p v) :
    p.asset = v.key ∧ p ∈ w.held ∧ StakeAsset.Eligible w.classes v.key.carrier := by
  obtain ⟨_,ok,rfl⟩ := a
  exact ⟨rfl,ok.2.2.1,ok.1⟩

-- spec: perm.define perm.deed perm.invariant
def Sound (ledger : World R) :=
  ∀ k (ok : StakeAsset.Eligible ledger.classes k),
    @StakeStore.Safe _ (ledger.law k ok) (ledger.stores k)

-- spec: perm.define perm.deed perm.invariant
theorem live (h : Sound w) (p : Slot) (v : Value R) (a : Owns w p v) :
    v.key.name < (w.stores v.key.carrier).next ∧
    ((w.stores v.key.carrier).pool v.key.name)[p.position]? = some v.stake := by
  obtain ⟨x,ok,rfl⟩ := a
  have safe := h p.asset.carrier ok.1
  exact ⟨StakeStore.issued safe.1 ok.2.2.2.2,ok.2.2.2.2⟩

-- spec: perm.define perm.deed perm.charter perm.invariant
theorem certified (h : Sound w) (p : Slot) (v : Value R) (a : Owns w p v) :
    @Charter.valid _ (w.law v.key.carrier (indexed w a).2.2) v.stake := by
  obtain ⟨x,ok,rfl⟩ := a
  letI := w.law p.asset.carrier ok.1
  exact (GrantShare.entitled _ (h _ ok.1) p _ ok).2.2

end Reference.Validity.GrantFamily
