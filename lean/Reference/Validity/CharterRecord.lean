import Reference.Validity.DetermineReader
import Reference.Validity.StakeAsset

/-! At a resolved record field the asset comes from an earlier
index or slot. A wrapper can also carry an independent tag. Compare the
full receiver arguments and the field share after known transports.
The caller has already supplied the proof identifying the stake. -/
namespace Reference.Validity.CharterRecord
open StakeAsset CharterReader

-- spec: perm.charter
structure Wrapper where
  charter : Nat
  asset : Asset
  stake : Nat
  tag : Option Nat
  deriving DecidableEq

-- spec: perm.charter
structure Record where
  declared : Wrapper
  owned : Argument
  payload : Nat
  deriving DecidableEq

-- spec: perm.charter
def call (v : Record) : Call :=
  ⟨v.declared.charter,some (v.declared.asset.name,v.declared.stake),v.owned⟩

variable (e : Classes)

-- spec: perm.charter
def Valid (v out : Record) :=
  Eligible e v.declared.charter ∧ v.declared.asset.carrier = v.declared.charter ∧
  CharterReader.Valid (call v) v.owned ∧ out = v

-- spec: perm.charter
def pack (v : Record) : Except Unit Record := do
  let _ ← StakeAsset.check e (.pass v.declared.charter v.declared.asset)
  let _ ← inspect (call v)
  return v

-- spec: perm.charter
theorem asset (a : Asset) (c : Nat) (x : Result) :
    StakeAsset.check e (.pass c a) = .ok x ↔ Eligible e c ∧ a.carrier = c ∧ x = .asset a := by
  rcases a with ⟨d,n⟩
  rw [StakeAsset.checked]
  constructor
  · intro h; cases h with
    | pass ok => exact ⟨ok,rfl,rfl⟩
  · rintro ⟨ok,h,rfl⟩
    change d = c at h
    subst d; exact .pass ok

-- spec: perm.charter
theorem packed (v out : Record) : pack e v = .ok out ↔ Valid e v out := by
  simp only [pack,bind_ok,asset,inspected,pure,Except.pure,Except.ok.injEq,
    Valid,CharterReader.Valid,call]
  constructor
  · rintro ⟨_,⟨ok,k,rfl⟩,_,⟨rfl,c,m⟩,rfl⟩
    exact ⟨ok,k,⟨trivial,c,m⟩,rfl⟩
  · rintro ⟨ok,k,⟨_,c,m⟩,rfl⟩
    exact ⟨_,⟨ok,k,rfl⟩,_,⟨rfl,c,m⟩,rfl⟩

-- spec: perm.charter
def stage := Stage.ofDecision (pack e) (Valid e) (packed e)

-- spec: perm.charter perm.asset fn.contract.determined
theorem agreement (v out : Record) :
    Valid e v out ↔ Eligible e v.declared.charter ∧
      v.declared.asset.carrier = v.declared.charter ∧
      v.declared.charter = v.owned.carrier ∧ DetermineReader.Agrees (call v) ∧ out = v := by
  have h : CharterReader.Valid (call v) v.owned ↔
      v.declared.charter = v.owned.carrier ∧ DetermineReader.Agrees (call v) :=
    DetermineReader.exact_reading _
  rw [Valid,h,and_assoc]

-- spec: perm.charter perm.asset
theorem indices (v out : Record) : Valid e v out ↔
    Eligible e v.declared.charter ∧
    v.declared.asset = ⟨v.declared.charter,v.owned.key⟩ ∧
    v.declared.charter = v.owned.carrier ∧
    v.declared.stake = v.owned.stake ∧ out = v := by
  rcases v with ⟨⟨c,⟨a,k⟩,s,t⟩,⟨d,j,r⟩,b⟩
  simp [Valid,CharterReader.Valid,call,and_assoc,and_left_comm,and_comm]

-- spec: perm.charter
theorem wrong_key (v : Record) (bad : v.declared.asset.name ≠ v.owned.key) :
    (stage e).check v = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h⟩
  exact bad (congrArg Asset.name ((indices ..).mp h).2.1)

end Reference.Validity.CharterRecord
