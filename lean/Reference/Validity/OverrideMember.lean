import Reference.Validity.OverrideContract
import Reference.Validity.LawTarget

/-! The inherited key names a previously checked, specialized default.
Supplying a body invokes exactly the ordinary member judgment, with
the aligned declaration as its goal. The error type of that judgment
is preserved. An unsuccessful override cannot fall back to a default. -/
namespace Reference.Validity.OverrideMember
open OverrideContract LawTarget

variable {B O E : Type}

-- spec: gen.trait.default.override gen.trait.contract
structure Submission (B : Type) where
  key : Key
  signature : Contract
  body : B

-- spec: gen.trait.default.override gen.trait.contract
structure Job (B : Type) where
  key : Key
  header : Header
  contract : List SignatureCall.Binding
  body : B

-- spec: gen.trait.default.override gen.trait.contract
def goal (d : Contract) (s : Submission B) : Job B :=
  ⟨s.key,d.header,SignatureView.view d.fields,s.body⟩

-- spec: gen.trait.default.override gen.trait.default
inductive Result (O : Type) where
  | inherited (key : Key)
  | defined (key : Key) (output : O)

-- spec: gen.trait.default.override gen.trait.default
inductive Fault (E : Type) where
  | missing
  | mismatch
  | body (err : E)

-- spec: gen.trait.default.override gen.trait.contract gen.trait.default
def check (p : Stage (Job B) O E) (d : Contract) (prior : Option Key)
    (written : Option (Submission B)) : Except (Fault E) (Result O) :=
  match select (.implementation (written.map Submission.key) prior) with
  | .ok (some k) =>
    match written with
    | none => .ok (.inherited k)
    | some s =>
      match agree d s.signature with
      | .error _ => .error .mismatch
      | .ok bs =>
        match p.check ⟨k,d.header,bs,s.body⟩ with
        | .error e => .error (.body e)
        | .ok out => .ok (.defined k out)
  | _ => .error .missing

-- spec: gen.trait.default.override gen.trait.contract
theorem supplied (p : Stage (Job B) O E) (d : Contract) (prior : Option Key)
    (s : Submission B) :
    check p d prior (some s) =
      if d.header = s.signature.header ∧ SignatureView.view d.fields = SignatureView.view s.signature.fields
      then match p.check (goal d s) with
        | .error e => .error (.body e)
        | .ok out => .ok (.defined s.key out)
      else .error .mismatch := by
  simp only [check,Option.map,LawTarget.select,agree,SignatureView.restate,goal]
  by_cases h : d.header = s.signature.header <;>
    by_cases v : SignatureView.view d.fields = SignatureView.view s.signature.fields <;>
    simp [h,v]

-- spec: gen.trait.default.override gen.trait.default
theorem same (p : Stage (Job B) O E) (d : Contract) (k : Key) (s : Submission B) :
    check p d (some k) (some s) = check p d none (some s) := by
  rw [supplied,supplied]

-- spec: gen.trait.default.override gen.trait.contract
def Matches (d : Contract) (s : Submission B) :=
  d.header = s.signature.header ∧ SignatureView.view d.fields = SignatureView.view s.signature.fields

-- spec: gen.trait.default.override gen.trait.default gen.trait.contract
def Valid (p : Stage (Job B) O E) (d : Contract) (prior : Option Key) :
    Option (Submission B) → Result O → Prop
  | none, .inherited k => prior = some k
  | some s, .defined k o => k = s.key ∧ Matches d s ∧ p.valid (goal d s) o
  | _, _ => False

-- spec: gen.trait.default.override gen.trait.default gen.trait.contract
def Rejects (p : Stage (Job B) O E) (d : Contract) (prior : Option Key) :
    Option (Submission B) → Fault E → Prop
  | none, .missing => prior = none
  | some s, .mismatch => ¬ Matches d s
  | some s, .body e => Matches d s ∧ p.rejects (goal d s) e
  | _, _ => False

-- spec: gen.trait.default.override gen.trait.default gen.trait.contract
theorem accepted (p : Stage (Job B) O E) (d : Contract) (prior : Option Key)
    (w : Option (Submission B)) (o : Result O) :
    check p d prior w = .ok o ↔ Valid p d prior w o := by
  cases w with
  | none => cases prior <;> cases o <;> simp [check,select,Valid,eq_comm]
  | some s =>
    rw [supplied]
    split
    · cases h : p.check (goal d s) <;> cases o <;>
        simp_all [Valid,Matches,← p.accepts] <;> simp [eq_comm]
    · cases o <;> simp_all [Valid,Matches]

-- spec: gen.trait.default.override gen.trait.default gen.trait.contract
theorem rejected (p : Stage (Job B) O E) (d : Contract) (prior : Option Key)
    (w : Option (Submission B)) (e : Fault E) :
    check p d prior w = .error e ↔ Rejects p d prior w e := by
  cases w with
  | none => cases prior <;> cases e <;> simp [check,select,Rejects]
  | some s =>
    rw [supplied]
    split
    · cases h : p.check (goal d s) <;> cases e <;>
        simp_all [Rejects,Matches,← p.errors]
    · cases e <;> simp_all [Rejects,Matches]

-- spec: gen.trait.default.override gen.trait.default gen.trait.contract
def stage (p : Stage (Job B) O E) (d : Contract) (prior : Option Key) :
    Stage (Option (Submission B)) (Result O) (Fault E) :=
  ⟨Valid p d prior,Rejects p d prior,check p d prior,accepted p d prior,rejected p d prior⟩

-- spec: gen.trait.default.override gen.trait.contract gen.trait.contract.restate core.check.generic-logic
theorem consistent (p : Stage (Job B) O E) (d : Contract) (prior : Option Key)
    (s : Submission B) (k : Key) (o : O) (original : List SignatureEntry.Entry)
    (ok : check p d prior (some s) = .ok (.defined k o)) :
    select (.implementation (some s.key) prior) = .ok (some k) ∧
    SignatureView.select original s.signature.fields .concrete = (goal d s).contract ∧
    SignatureView.select original s.signature.fields .throughBound = SignatureView.view original ∧
    p.valid (goal d s) o := by
  have v := (accepted ..).mp ok
  change k = s.key ∧ Matches d s ∧ p.valid (goal d s) o at v
  obtain ⟨rfl,⟨h,f⟩,body⟩ := v
  have views := OverrideContract.clients original d s.signature (SignatureView.view d.fields)
    ((matched ..).mpr ⟨h,rfl,f.symm⟩)
  exact ⟨(LawTarget.supplied _ prior).1,views.1,views.2.1,body⟩

end Reference.Validity.OverrideMember
