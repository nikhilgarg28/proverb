import Reference.Validity.SealValue

/-! Trace one occurrence back through already checked calls and
returns. A function may pass the value as an argument or as a result.
Local moves and packaging leave the producing function unchanged.
The route starts at construction. Earlier boundary inputs are followed
back to their own origins. The library's issuance policy is separate. -/
namespace Reference.Validity.SealOrigin
open OpeningAccess SealLayout SealBoundary

-- spec: perm.struct
structure FunctionSite where
  home : Home
  id : Nat

-- spec: perm.struct
inductive Way where
  | argument | result

-- spec: perm.struct
structure Transfer where
  sender : FunctionSite
  receiver : FunctionSite
  way : Way

variable (s : Schema) (builder : FunctionSite)

-- spec: perm.struct
inductive Route : List Transfer → FunctionSite → Prop where
  | start : Allowed s ⟨builder.home,.build⟩ .build → Route [] builder
  | step {xs : List Transfer} {e : Transfer} : Route xs e.sender → Route (e :: xs) e.receiver

-- spec: perm.struct
def Crosses (e : Transfer) :=
  Descendant s.home e.sender.home ∧ ¬ Descendant s.home e.receiver.home

-- spec: perm.struct
def trace : List Transfer → Except Unit FunctionSite
  | [] => do
    let _ ← verify s ⟨builder.home,.build⟩
    return builder
  | e :: xs => do
    let prior ← trace xs
    if prior.id = e.sender.id ∧ prior.home.unitId = e.sender.home.unitId ∧
        prior.home.path = e.sender.home.path then .ok e.receiver else .error ()

-- spec: perm.struct
theorem origin (h : Allowed s ⟨builder.home,.build⟩ a) : a = .build := h.2

-- spec: perm.struct
theorem traced (xs : List Transfer) (dst : FunctionSite) :
    trace s builder xs = .ok dst ↔ Route s builder xs dst := by
  induction xs generalizing dst with
  | nil =>
    rw [trace,bind_ok]
    constructor
    · rintro ⟨_,v,h⟩
      have a := (verified ..).mp v
      cases origin s builder a
      cases h
      exact .start a
    · intro h
      cases h with
      | start m => exact ⟨_,(verified ..).mpr m,rfl⟩
  | cons e xs ih =>
    simp only [trace,bind_ok,ih,guard_success,Except.ok.injEq]
    constructor
    · rintro ⟨⟨⟨u,x⟩,i⟩,p,⟨a,b,c⟩,rfl⟩
      change i = _ at a
      change u = _ at b
      change x = _ at c
      subst i; subst u; subst x
      exact .step p
    · intro h; cases h with
      | step p => exact ⟨_,p,⟨rfl,rfl,rfl⟩,rfl⟩

-- spec: perm.struct
def stage := Stage.ofDecision (trace s builder) (Route s builder) (traced s builder)

variable {s builder}

-- spec: perm.struct
theorem built_inside (ok : Sealed s) (h : Route s builder xs dst) :
    Descendant s.home builder.home := by
  induction h with
  | start a => exact ((SealAgreement.core_iff ok _ _).mp a).1 trivial
  | step _ ih => exact ih

-- spec: perm.struct
theorem crossed (ok : Sealed s) (h : Route s builder xs dst)
    (outside : ¬ Descendant s.home dst.home) : ∃ e ∈ xs, Crosses s e := by
  induction h with
  | start a => exact (outside (((SealAgreement.core_iff ok _ _).mp a).1 trivial)).elim
  | @step _ e _ ih =>
    cases t : within s.home e.sender.home with
    | true => exact ⟨e,.head _,(ancestry ..).mp t,outside⟩
    | false =>
      obtain ⟨prior,m,c⟩ := ih (fun d => Bool.noConfusion (t.symm.trans ((ancestry ..).mpr d)))
      exact ⟨prior,.tail _ m,c⟩

-- spec: perm.struct
theorem trusted (ok : Sealed s) (h : Route s builder xs dst)
    (issue : FunctionSite → Prop)
    (policy : ∀ f, Descendant s.home f.home → issue f) : issue builder :=
  policy _ (built_inside ok h)

-- spec: perm.struct
theorem unchecked (ok : Sealed s) (inside : Descendant s.home builder.home) :
    (stage s builder).check [] = .ok builder ∧
      ¬ (∀ issue : FunctionSite → Prop, Route s builder [] builder → issue builder) := by
  have made : Route s builder [] builder :=
    .start ((SealAgreement.core_iff ok _ _).mpr ⟨fun _ => inside,rfl⟩)
  exact ⟨(Stage.accepts ..).mpr made,fun h => h (fun _ => False) made⟩

end Reference.Validity.SealOrigin
