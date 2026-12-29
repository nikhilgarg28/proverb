import Reference.Validity.SealAgreement

/-! A named use of an already resolved field. Test both the
containing type and the selected field at the caller, then the
additional restriction for a sealed type. A public field may be
read without allowing the receiver to be taken apart. -/
namespace Reference.Validity.SealField
open OpeningAccess OpeningAudience SealLayout SealBoundary

-- spec: perm.struct mod.vis.fields
inductive Use where
  | read | literal | pattern | move

-- spec: perm.struct mod.vis.fields
def action (i : Nat) : Use → Action
  | .read => .read i
  | .literal => .build
  | .pattern => .destruct
  | .move => .move i

-- spec: perm.struct mod.vis.fields
structure Request where
  site : SealDefault.Location
  field : Nat
  kind : Use
  reachable : Bool

variable (s : Schema) (container : Visibility)

-- spec: perm.struct mod.vis.fields
def Valid (r : Request) (a : Action) :=
  ∃ f, s.fields[r.field]? = some f ∧ r.reachable = true ∧
    Visible r.site.home container ∧ Visible r.site.home f.audience ∧
    Permitted s r.site.home (action r.field r.kind) ∧ a = action r.field r.kind

-- spec: perm.struct mod.vis.fields
def selectField (r : Request) : Except Unit Action := do
  match s.fields[r.field]? with
  | none => .error ()
  | some f =>
    if r.reachable && access ⟨container,f.audience⟩ r.site.home then
      ((pipeline s).check ⟨r.site,action r.field r.kind⟩).mapError fun _ => ()
    else .error ()

variable {s} (ok : Sealed s)

include ok in
-- spec: perm.struct mod.vis.fields
theorem selected (r : Request) (a : Action) :
    selectField s container r = .ok a ↔ Valid s container r a := by
  cases eq : s.fields[r.field]? with
  | none => simp [selectField,eq,Valid]
  | some f =>
    simp only [selectField,Valid,eq,guard_success,Bool.and_eq_true,accessible,Admits,
      observed_ok,SealAgreement.joined ok,Option.some.injEq,exists_eq_left',and_assoc]

-- spec: perm.struct mod.vis.fields
def stage (ok : Sealed s) :=
  Stage.ofDecision (selectField s container) (Valid s container) (selected container ok)

include ok in
-- spec: perm.struct mod.vis.fields
theorem denied (r : Request) (m : s.fields[r.field]? = some f)
    (hidden : ¬ Visible r.site.home f.audience ∨ ¬ Visible r.site.home container) :
    (stage container ok).check r = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,eq,_,c,h,_⟩
  cases m.symm.trans eq
  exact hidden.elim (fun bad => bad h) (fun bad => bad c)

include ok in
-- spec: perm.struct mod.vis.fields
theorem public_field (loc : SealDefault.Location) (n : Nat)
    (declared : s.fields[n]? = some f) (visible : Visible loc.home container)
    (published : f.audience = .everywhere) (external : ¬ Descendant s.home loc.home) :
    (stage container ok).check ⟨loc,n,.read,true⟩ = .ok (.read n) ∧
    (stage container ok).check ⟨loc,n,.move,true⟩ = .error () := by
  constructor
  · rw [Stage.accepts]
    exact ⟨_,declared,rfl,visible,by rw [published]; trivial,fun h => False.elim h,rfl⟩
  · rw [Stage.errors]
    rintro ⟨_,_,_,_,_,_,guard,_⟩
    exact external (guard trivial)

end Reference.Validity.SealField
