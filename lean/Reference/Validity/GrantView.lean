import Reference.Validity.GrantLife
import Reference.Validity.SealCases

/-! The public lifetime parameter indexes a sealed, linear value. In the library interpretation a private position maps to a Live stake under its asset. The position and its charter do not become public fields. -/
namespace Reference.Validity.GrantView
open GrantLife GrantFamily SealCases
open GrantShare (Slot)
attribute [local instance] law

-- spec: perm.define
def classes : StakeAsset.Classes := ⟨fun i => decide (i = 0),fun i => decide (i = 0)⟩

-- spec: perm.define
abbrev Family (_ : Nat) := Phase

-- spec: perm.define
def position (key : Nat) : Slot := ⟨⟨0,key⟩,0⟩

-- spec: perm.define
def source : GrantLibrary.Definition :=
  .wrapper ⟨.ordinary,ticket⟩ (.view 0 (.use (.share 0)))

-- spec: perm.define
def support (s : StakeStore.State Phase) (held : List Slot) : World Family :=
  ⟨classes,fun _ _ => law,fun _ => s,held⟩

-- spec: perm.define
def live (key : Nat) : Value Family := ⟨⟨0,key⟩,.live⟩

variable (s : StakeStore.State Phase) (held : List Slot)

-- spec: perm.define perm.struct
theorem layout (key unitValue : Nat) :
    (GrantLibrary.stage classes).check source = .ok [0] ∧
    (SealValue.stage ticket).check ⟨[key],[unitValue]⟩ = .ok ⟨[key],[],true⟩ ∧
    (SealBoundary.core ticket).check ⟨user,.build⟩ = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: perm.define perm.deed
theorem represented (key : Nat) :
    (GrantBundle.stage (support s held)).check ⟨source,[position key]⟩ = .ok [live key] ↔
      position key ∈ held ∧ (s.pool key)[0]? = some .live := by
  rw [Stage.accepts]
  constructor
  · intro ok
    cases ok.2.2 with
    | cons a =>
      obtain ⟨v,h,eq⟩ := a
      change Value.mk (R := Family) ⟨0,key⟩ Phase.live = ⟨⟨0,key⟩,v⟩ at eq
      cases eq
      exact ⟨h.2.2.1,h.2.2.2.2⟩
  · rintro ⟨mem,found⟩
    have ok := ((GrantLibrary.stage classes).accepts ..).mp (layout key 0).1
    exact ⟨ok,by simp,.cons ⟨.live,⟨⟨rfl,rfl⟩,rfl,mem,rfl,found⟩,rfl⟩ .nil⟩

-- spec: perm.define perm.deed perm.rules
theorem change (safe : StakeStore.Safe s) :
    let key := s.next
    let first := StakeStore.issue s .live
    let final := StakeStore.replace first key [.ended]
    let ps := [position key]
    let q : GrantBundle.Request := ⟨source,ps⟩
    (GrantBundle.stage (support first ps)).check q = .ok [live key] ∧
    (GrantBundle.stage (support final ps)).check q ≠ .ok [live key] ∧
    StakeStore.Safe final := by
  intro key first final ps q
  have a : (first.pool key)[0]? = some .live := by
    simp [first,key,StakeStore.issue,Proverb.Charter.Ledger.set]
  have b : (final.pool key)[0]? = some .ended := by
    simp [final,StakeStore.replace,Proverb.Charter.Ledger.set]
  refine ⟨(represented first ps key).mpr ⟨.head _,a⟩,?_,(lifetime s safe).2.2.2.1⟩
  intro ok
  have found := ((represented final ps key).mp ok).2
  rw [b] at found
  cases found

end Reference.Validity.GrantView
