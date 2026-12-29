import Reference.Validity.GrantShare
import Reference.Validity.CharterRecord

/-! An ordinary wrapper can have a separate generic type parameter. Its declared trait requirements and associated result choice are independent of the charter. Resolved evidence consists of exact pairs of trait and type identities. Logical arguments are compared after authorized transports. -/
namespace Reference.Validity.GrantRecord
open CharterRecord (Record)
open StakeAsset

-- spec: perm.define
structure Instance where
  generic : Nat
  constraints : List Nat
  value : Record
  deriving DecidableEq

-- spec: perm.define
structure Evidence where
  trait : Nat
  argument : Nat
  deriving DecidableEq

-- spec: perm.define
structure Env where
  classes : Classes
  evidence : List Evidence

variable (e : Env)

-- spec: perm.define
def Bound (x : Instance) :=
  ∀ t ∈ x.constraints, Evidence.mk t x.generic ∈ e.evidence

-- spec: perm.define
def Valid (x y : Instance) :=
  Bound e x ∧ CharterRecord.Valid e.classes x.value x.value ∧ x = y

-- spec: perm.define
def check (x : Instance) : Except Unit Instance := do
  if x.constraints.all (fun t => decide (Evidence.mk t x.generic ∈ e.evidence)) then
    let _ ← CharterRecord.pack e.classes x.value
    .ok x
  else .error ()

-- spec: perm.define perm.deed perm.charter
theorem checked (x y : Instance) : check e x = .ok y ↔ Valid e x y := by
  simp only [check,guard_success,List.all_eq_true,decide_eq_true_eq,bind_ok,
    CharterRecord.packed,Except.ok.injEq,Valid,Bound]
  constructor
  · rintro ⟨b,_,⟨eligible,id,call,_⟩,rfl⟩
    exact ⟨b,⟨eligible,id,call,rfl⟩,rfl⟩
  · rintro ⟨b,p,rfl⟩
    exact ⟨b,_,p,rfl⟩

-- spec: perm.define
def stage := Stage.ofDecision (check e) (Valid e) (checked e)

-- spec: perm.define
theorem missing (x : Instance) (need : t ∈ x.constraints)
    (bad : Evidence.mk t x.generic ∉ e.evidence) : (stage e).check x = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,ok,_⟩ => bad (ok _ need)

-- spec: perm.define perm.deed perm.asset
theorem apart (x : Instance) (bad : x.value.declared.asset.name ≠ x.value.owned.key) :
    (stage e).check x = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,v,_⟩
  exact bad (congrArg Asset.name ((CharterRecord.indices ..).mp v).2.1)

-- spec: perm.define perm.deed
theorem indices (x y : Instance) (ok : Valid e x y) :
    y.value.declared.asset = ⟨x.value.owned.carrier,x.value.owned.key⟩ ∧
    y.value.declared.stake = x.value.owned.stake ∧ y.generic = x.generic ∧
    y.value.payload = x.value.payload := by
  obtain ⟨_,p,rfl⟩ := ok
  obtain ⟨_,key,c,v,_⟩ := (CharterRecord.indices ..).mp p
  exact ⟨key.trans (by rw [c]),v,rfl,rfl⟩

open GrantShare

variable {R : Type} (s : StakeStore.State R) (held : List GrantShare.Slot) (term : Nat → R)

-- spec: perm.define perm.deed
def Represents (i : Nat) (x : Instance) :=
  let a := x.value.owned
  let asset : Asset := ⟨a.carrier,a.key⟩
  Owns ⟨a.carrier,e.classes,s,held⟩ ⟨asset,i⟩ ⟨asset,term a.stake⟩

-- spec: perm.define perm.deed perm.rules
theorem retained [Proverb.Charter R] (safe : StakeStore.Safe s)
    (ok : Valid e x y) (live : Represents e s held term i x) :
    let a := y.value.declared
    StakeCertificate.Permitted s (.validate ⟨a.asset.name,i⟩) ⟨s,.validated (term a.stake)⟩ ∧
    Proverb.Charter.valid (term a.stake) := by
  obtain ⟨key,stake,_⟩ := indices e x y ok
  dsimp only
  rw [key,stake]
  exact (entitled ⟨x.value.owned.carrier,e.classes,s,held⟩ safe _ _ live).2

end Reference.Validity.GrantRecord
