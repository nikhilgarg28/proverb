import Reference.Validity.ForeignValue

/-! Apply value qualification to annotations on declarations and to
resolved signatures. Qualification precedes publication or reachability. -/
namespace Reference.Validity.ForeignDeclaration
open ForeignValue

-- spec: trust.abi.type trust.abi.values
theorem fields (u : Use) (f : Flags) (ts : List Ty) (p : Passing) :
    admit u (.record f ts) = .ok p ↔
      f = ⟨true,true,true,true⟩ ∧ ts ≠ [] ∧
      (∀ t ∈ ts, admit .field t = .ok .value) ∧ p = .value := by
  simp only [admitted]
  constructor
  · intro ok
    cases ok with | record ne all => exact ⟨rfl,ne,all,rfl⟩
  · rintro ⟨rfl,ne,all,rfl⟩
    exact .record ne all

-- spec: trust.abi.type trust.abi.values
theorem nested (u : Use) (f : Flags) (ts : List Ty) (t : Ty) (mem : t ∈ ts)
    (no : admit .field t = .error ()) : admit u (.record f ts) = .error () := by
  cases eq : admit u (.record f ts) with
  | error => rfl
  | ok p =>
    have ok := ((fields ..).mp eq).2.2.1 t mem
    rw [no] at ok
    contradiction

-- spec: trust.abi.type
inductive Form where
  | record (runtime copyable discardable : Bool) (fields : List Ty)
  | alias (t : Ty)
  | enumeration | union
  | unsupported

-- spec: trust.abi.type
structure Declaration where
  marked : Bool
  visible : Bool
  used : Bool
  form : Form

-- spec: trust.abi.type
def target (d : Declaration) : Ty :=
  match d.form with
  | .record r c e ts => .record ⟨d.marked,r,c,e⟩ ts
  | .alias t => .alias t
  | .enumeration => .excluded .enumeration
  | .union => .excluded .union
  | .unsupported => .excluded .other

-- spec: trust.abi.type
def check (d : Declaration) :=
  if d.marked then classify .field (target d) == some .value else true

-- spec: trust.abi.type
theorem checked (d : Declaration) :
    check d = true ↔ (d.marked = true → Permitted .field (target d) .value) := by
  cases h : d.marked <;> simp [check,h,recognized]

-- spec: trust.abi.type
def validate (ds : List Declaration) : Except Unit (List Declaration) :=
  if ds.all check then .ok ds else .error ()

-- spec: trust.abi.type
theorem validated (ds out : List Declaration) :
    validate ds = .ok out ↔
      (∀ d ∈ ds, d.marked = true → Permitted .field (target d) .value) ∧ out = ds := by
  simp only [validate,← checked,← List.all_eq_true]
  cases ds.all check <;> simp [eq_comm]

-- spec: trust.abi.type
def stage : Stage (List Declaration) (List Declaration) Unit :=
  Stage.ofDecision validate
    (fun ds out => (∀ d ∈ ds, d.marked = true → Permitted .field (target d) .value) ∧ out = ds)
    validated

-- spec: trust.abi.type
theorem mandatory (ds : List Declaration) (d : Declaration) (mem : d ∈ ds)
    (marked : d.marked = true) (bad : admit .field (target d) = .error ()) :
    validate ds = .error () := by
  cases h : validate ds with
  | error => rfl
  | ok =>
    have ok := (admitted ..).mpr (((validated ..).mp h).1 d mem marked)
    rw [bad] at ok
    contradiction

-- spec: trust.abi.type
theorem alias_target (t : Ty) (pub used : Bool) :
    check ⟨true,pub,used,.alias t⟩ = true ↔ admit .field t = .ok .value := by
  rw [checked,admitted]
  simp only [target,forall_const]
  rw [← admitted,transparent,admitted]

-- spec: trust.abi.values
structure Signature where
  inputs : List Ty
  result : Ty

-- spec: trust.abi.values
def signature (s : Signature) : Except Unit Passing :=
  if s.inputs.all (fun t => classify .parameter t == some .value)
  then admit .result s.result else .error ()

-- spec: trust.abi.values
theorem boundary (s : Signature) (p : Passing) :
    signature s = .ok p ↔
      (∀ t ∈ s.inputs, Permitted .parameter t .value) ∧ Permitted .result s.result p := by
  have ok : s.inputs.all (fun t => classify .parameter t == some .value) = true ↔
      ∀ t ∈ s.inputs, Permitted .parameter t .value := by
    simp [List.all_eq_true,recognized]
  rw [← ok,← admitted]
  unfold signature
  cases s.inputs.all (fun t => classify .parameter t == some .value) <;> simp

-- spec: trust.abi.values
def signatureStage : Stage Signature Passing Unit :=
  Stage.ofDecision signature
    (fun s p => (∀ t ∈ s.inputs, Permitted .parameter t .value) ∧ Permitted .result s.result p)
    boundary

-- spec: trust.abi.values
def fragment (supported : Signature → Bool) (s : Signature) :=
  if supported s then signature s else .error ()

-- spec: trust.abi.values
theorem subset (supported : Signature → Bool) (s : Signature) (p : Passing) :
    fragment supported s = .ok p ↔ supported s = true ∧ signature s = .ok p := by
  cases h : supported s <;> simp [fragment,h]

end Reference.Validity.ForeignDeclaration
