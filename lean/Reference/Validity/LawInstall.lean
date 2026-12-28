import Reference.Validity.LawInvoke
import Reference.Validity.OverrideMember
import Reference.Validity.Equivalence

/-! Implementation admission at an already identified law. The contract
is the aligned body goal. The ordinary proof judgment supplies a term of
the universal claim or reports failure. Only an already checked default
can supply a proof when the implementation omits this member. -/
namespace Reference.Validity.LawInstall
open LawTarget OverrideMember OverrideContract Reference.Validity.Equivalence

variable {C : Prop}

-- spec: gen.trait.laws gen.trait.default.override
def verify (j : Job (Body C)) : Except Unit Unit :=
  match j.body with
  | .proved _ => .ok ()
  | .invalid | .missing => .error ()

-- spec: gen.trait.laws gen.trait.default.override
theorem verified (j : Job (Body C)) (u : Unit) :
    verify j = .ok u ↔ Supplies j.body := by
  cases u
  rw [body_verdict]
  unfold verify
  cases j.body <;> simp [Body.diagnostic]

-- spec: gen.trait.laws gen.trait.default.override
def body (C : Prop) : Stage (Job (Body C)) Unit Unit :=
  Stage.ofDecision verify (fun j _ => Supplies j.body) verified

-- spec: gen.trait.laws gen.trait.default gen.trait.default.override
structure Source (C : Prop) where
  expected : Contract
  defaultBody : Option (Key × PLift C)
  written : Option (Submission (Body C))

-- spec: gen.trait.laws gen.trait.default gen.trait.default.override
def install (x : Source C) :=
  OverrideMember.check (body C) x.expected (x.defaultBody.map Prod.fst) x.written

-- spec: gen.trait.laws gen.trait.default gen.trait.default.override
def Admits (x : Source C) : Result Unit → Prop
  | .inherited k => x.written = none ∧ ∃ h, x.defaultBody = some (k,h)
  | .defined k _ => ∃ s, x.written = some s ∧ k = s.key ∧ Matches x.expected s ∧ Supplies s.body

-- spec: gen.trait.laws gen.trait.default gen.trait.default.override
theorem installed (x : Source C) (out : Result Unit) :
    install x = .ok out ↔ Admits x out := by
  rw [install,OverrideMember.accepted]
  rcases x with ⟨expected,prior,written⟩
  cases written <;> cases out <;>
    simp [OverrideMember.Valid,Admits,Option.map_eq_some_iff,body,Stage.ofDecision,goal]

-- spec: gen.trait.laws gen.trait.default gen.trait.default.override
theorem refused (x : Source C) (e : Fault Unit) :
    install x = .error e ↔
      Rejects (body C) x.expected (x.defaultBody.map Prod.fst) x.written e :=
  OverrideMember.rejected ..

-- spec: gen.trait.laws gen.trait.default gen.trait.default.override
def stage (C : Prop) : Stage (Source C) (Result Unit) (Fault Unit) :=
  ⟨Admits,fun x => Rejects (body C) x.expected (x.defaultBody.map Prod.fst) x.written,
    install,installed,refused⟩

-- spec: gen.trait.laws gen.trait.default
theorem proved {x : Source C} {out : Result Unit} (ok : install x = .ok out) : C := by
  have h := (installed ..).mp ok
  cases out with
  | inherited => obtain ⟨term,_⟩ := h.2; exact term.down
  | defined =>
    obtain ⟨s,_,_,_,supply⟩ := h
    generalize s.body = b at supply
    cases supply with
    | proved term => exact term

-- spec: gen.trait.laws gen.trait.default.override
theorem invalid (d : Contract) (prior : Option (Key × PLift C)) (s : Submission (Body C))
    (same : Matches d s) (bad : ¬ Supplies s.body) :
    install ⟨d,prior,some s⟩ = .error (.body ()) := by
  apply (refused ..).mpr
  exact ⟨same,fun ⟨_,h⟩ => bad h⟩

-- spec: gen.trait.laws gen.trait.default
theorem required (d : Contract) :
    install (C := C) ⟨d,none,none⟩ = .error .missing := rfl

end Reference.Validity.LawInstall
