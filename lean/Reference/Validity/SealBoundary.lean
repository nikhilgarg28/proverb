import Reference.Validity.SealLayout

/-! Gate direct operations after ordinary path, field, type and
ownership checks. Moving even a public field out of a sealed record
opens the record. Reading a field without moving it has only the
ordinary field visibility check. An already visible function call
remains possible from anywhere its signature allows. -/
namespace Reference.Validity.SealBoundary
open OpeningAccess OpeningAudience SealLayout

-- spec: perm.struct
inductive Action where
  | build | destruct | move (field : Nat)
  | read (field : Nat) | call (fn : Nat)
  deriving DecidableEq

-- spec: perm.struct
def Direct : Action → Prop
  | .build | .destruct | .move _ => True
  | .read _ | .call _ => False

-- spec: perm.struct
def opens : Action → Bool
  | .build | .destruct | .move _ => true
  | .read _ | .call _ => false

-- spec: perm.struct
theorem direct (a : Action) : opens a = true ↔ Direct a := by
  cases a <;> simp [opens,Direct]

-- spec: perm.struct
structure Source where
  caller : SealDefault.Location
  act : Action

-- spec: perm.struct
structure Core where
  site : Home
  op : Action

-- spec: perm.struct
def lower (r : Source) : Core := ⟨r.caller.home,r.act⟩

variable (s : Schema)

-- spec: perm.struct
def Permitted (h : Home) (a : Action) :=
  Direct a → Descendant s.home h

-- spec: perm.struct
def Valid (r : Source) (o : Core) := Permitted s r.caller.home r.act ∧ o = lower r

-- spec: perm.struct
def elaborate (r : Source) : Except Unit Core :=
  if opens r.act && !within s.home r.caller.home then .error () else .ok (lower r)

-- spec: perm.struct
theorem elaborated (r : Source) (o : Core) : elaborate s r = .ok o ↔ Valid s r o := by
  rw [elaborate,exclude_success,Except.ok.injEq,Valid,Permitted,eq_comm (a := lower r)]
  simp only [Bool.and_eq_true,direct,Bool.not_eq_true']
  constructor
  · rintro ⟨h,eq⟩
    refine ⟨fun d => (ancestry ..).mp ?_,eq⟩
    cases t : within s.home r.caller.home with
    | true => rfl
    | false => exact (h ⟨d,t⟩).elim
  · rintro ⟨p,eq⟩
    exact ⟨fun ⟨d,bad⟩ => Bool.noConfusion (((ancestry ..).mpr (p d)).symm.trans bad),eq⟩

-- spec: perm.struct
def source := Stage.ofDecision (elaborate s) (Valid s) (elaborated s)

-- spec: perm.struct
def Allowed (r : Core) (a : Action) :=
  (∀ f ∈ s.fields, Private s.home f → Direct r.op → Visible r.site f.audience) ∧ a = r.op

-- spec: perm.struct
def verify (r : Core) : Except Unit Action :=
  if s.fields.all (fun f =>
      !(restricted s.home f && opens r.op) || f.audience.permits r.site)
  then .ok r.op else .error ()

-- spec: perm.struct mod.vis.default
theorem verified (r : Core) (a : Action) : verify s r = .ok a ↔ Allowed s r a := by
  rw [verify,guard_success,Except.ok.injEq,eq_comm (a := r.op),Allowed]
  simp only [List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',granted]
  constructor
  · rintro ⟨ok,eq⟩
    refine ⟨fun f m p d => ?_,eq⟩
    rcases ok f m with h|h
    · have yes := Bool.and_eq_true _ _ |>.mpr
        (And.intro ((private_iff ..).mpr p) ((direct ..).mpr d))
      exact (Bool.noConfusion (yes.symm.trans h))
    · exact h
  · rintro ⟨ok,eq⟩
    refine ⟨fun f m => ?_,eq⟩
    cases h : restricted s.home f && opens r.op with
    | false => exact .inl rfl
    | true =>
      rw [Bool.and_eq_true,private_iff,direct] at h
      exact .inr (ok f m h.1 h.2)

-- spec: perm.struct
def core := Stage.ofDecision (verify s) (Allowed s) (verified s)

-- spec: perm.struct
def pipeline := (source s).thenDo (core s)

end Reference.Validity.SealBoundary
