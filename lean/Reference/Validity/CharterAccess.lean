import Reference.Validity.CharterRecord
import Reference.Validity.CharterPaths

/-! Owner matching is separate from field checking. A share
projection used by an erased function is still an ordinary borrow.
Projection from a logical snapshot does not provide a place to borrow.
An owned call transfers the input. A record returned by a helper is
handled by the separate output judgment. -/
namespace Reference.Validity.CharterAccess
open CharterRecord StakeAsset

-- spec: perm.charter
inductive Caller where
  | runtime | erased | logical
  deriving DecidableEq

-- spec: perm.charter
inductive Mode where
  | owned | shared
  deriving DecidableEq

-- spec: perm.charter
structure Site where
  context : Caller
  owner : Wrapper
  required : Mode
  written : Mode
  argument : Record

variable (e : Classes)

-- spec: perm.charter
def Valid (s : Site) (remaining : Option Record) :=
  s.context ≠ .logical ∧ s.owner = s.argument.declared ∧
  s.written = s.required ∧ CharterRecord.Valid e s.argument s.argument ∧
  remaining = if s.required = .shared then some s.argument else none

-- spec: perm.charter
def pass (s : Site) : Except Unit (Option Record) := do
  if s.context = .logical then .error ()
  else if s.owner = s.argument.declared ∧ s.written = s.required then
    let v ← pack e s.argument
    return if s.required = .shared then some v else none
  else .error ()

-- spec: perm.charter
theorem passed (s : Site) (out : Option Record) : pass e s = .ok out ↔ Valid e s out := by
  simp only [pass,exclude_success,guard_success,bind_ok,packed,pure,Except.pure,Except.ok.injEq,
    Valid,CharterRecord.Valid]
  constructor
  · rintro ⟨ctx,⟨own,m⟩,_,⟨cl,k,a,rfl⟩,rfl⟩
    exact ⟨ctx,own,m,⟨cl,k,a,trivial⟩,rfl⟩
  · rintro ⟨ctx,own,m,⟨cl,k,a,_⟩,rfl⟩
    exact ⟨ctx,⟨own,m⟩,_,⟨cl,k,a,rfl⟩,rfl⟩

-- spec: perm.charter
def stage := Stage.ofDecision (pass e) (Valid e) (passed e)

-- spec: perm.charter
theorem reborrow (v : Record) (typed : CharterRecord.Valid e v v) :
    pass e ⟨.erased,v.declared,.shared,.shared,v⟩ = .ok (some v) ∧
    pass e ⟨.erased,v.declared,.owned,.owned,v⟩ = .ok none := by
  exact ⟨(passed ..).mpr ⟨(by intro bad; cases bad),rfl,rfl,typed,rfl⟩,
    (passed ..).mpr ⟨(by intro bad; cases bad),rfl,rfl,typed,rfl⟩⟩

-- spec: perm.charter
theorem logical (v : Record) (mode : Mode) :
    pass e ⟨.logical,v.declared,mode,mode,v⟩ = .error () := rfl

-- spec: perm.charter
theorem by_value (v : Record) :
    (stage e).check ⟨.erased,v.declared,.shared,.owned,v⟩ = .error () := by
  rw [Stage.errors]; rintro ⟨_,_,_,bad,_⟩; cases bad

-- spec: perm.charter
theorem wrong_owner (v : Record) (w : Wrapper) (m : Mode)
    (diff : w.asset ≠ v.declared.asset ∨ w.tag ≠ v.declared.tag) :
    (stage e).check ⟨.erased,w,m,m,v⟩ = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,eq,_⟩
  exact diff.elim (fun h => h (congrArg Wrapper.asset eq)) (fun h => h (congrArg Wrapper.tag eq))

end Reference.Validity.CharterAccess
