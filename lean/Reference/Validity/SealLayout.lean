import Reference.Validity.SealDefault

/-! The permission design discipline applies to a library declaration
intended to seal a permission. There is no nominal permission classifier
in the language. Ordinary structs need not pass this library judgment.
An ordinary payload may itself have unit type. A dedicated seal is a
private unit field when no other data need to be private. -/
namespace Reference.Validity.SealLayout
open OpeningAccess OpeningAudience

-- spec: perm.struct
inductive Form where
  | ordinary | legacyPerm | other
  deriving DecidableEq

-- spec: perm.struct
inductive Part where
  | state | data | seal
  deriving DecidableEq

-- spec: perm.struct
structure Field where
  part : Part
  audience : Visibility
  unitType : Bool

-- spec: perm.struct
structure Schema where
  home : Home
  fields : List Field
  discard : Bool

-- spec: perm.struct
structure Declaration where
  form : Form
  layout : Schema

-- spec: perm.struct
def Private (h : Home) (f : Field) :=
  ∀ site, Visible site f.audience ↔ Descendant h site

-- spec: perm.struct
def restricted (h : Home) (f : Field) :=
  f.audience.covers (.within h) && (Visibility.within h).covers f.audience

-- spec: perm.struct mod.vis.default
theorem private_iff (h : Home) (f : Field) : restricted h f = true ↔ Private h f := by
  simp only [restricted,Bool.and_eq_true,covers]
  exact ⟨fun ⟨a,b⟩ s => ⟨b s,a s⟩,fun p => ⟨fun s => (p s).mpr,fun s => (p s).mp⟩⟩

-- spec: perm.struct
def Payload (s : Schema) := ∃ f ∈ s.fields, f.part ≠ .seal ∧ Private s.home f

-- spec: perm.struct
def seals (s : Schema) := s.fields.filter (fun f => decide (f.part = .seal))

-- spec: perm.struct
def Dedicated (s : Schema) :=
  ∃ f, seals s = [f] ∧ Private s.home f ∧ f.unitType = true

-- spec: perm.struct
def Sealed (s : Schema) :=
  Payload s ∨ Dedicated s

-- spec: perm.struct
def test (s : Schema) :=
  s.fields.any (fun f => decide (f.part ≠ .seal) && restricted s.home f) ||
    match seals s with
    | [f] => restricted s.home f && f.unitType
    | _ => false

-- spec: perm.struct
theorem sealed_iff (s : Schema) : test s = true ↔ Sealed s := by
  simp only [test,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    private_iff,decide_eq_true_eq,Sealed,Payload,Dedicated]
  cases seals s with
  | nil => simp
  | cons f fs =>
    cases fs <;> simp [private_iff]

-- spec: perm.struct
def Valid (d : Declaration) (s : Schema) :=
  d.form = .ordinary ∧ Sealed d.layout ∧ d.layout = s

-- spec: perm.struct
def check (d : Declaration) : Except Unit Schema :=
  if d.form = .ordinary ∧ test d.layout then .ok d.layout else .error ()

-- spec: perm.struct
theorem checked (d : Declaration) (s : Schema) : check d = .ok s ↔ Valid d s := by
  rw [check,guard_success,sealed_iff,Except.ok.injEq,Valid,and_assoc]

-- spec: perm.struct
def stage := Stage.ofDecision check Valid checked

-- spec: perm.struct
theorem barrier (s : Schema) (ok : Sealed s) :
    ∃ f ∈ s.fields, Private s.home f := by
  rcases ok with ⟨f,m,_,h⟩|⟨f,m,h,_⟩
  · exact ⟨_,m,h⟩
  · have a : f ∈ seals s := by rw [m]; exact .head _
    exact ⟨f,(List.mem_filter.mp a).1,h⟩

-- spec: perm.struct
theorem unit (s : Schema) (h : ¬ Payload s) :
    (stage.check ⟨.ordinary,s⟩ = .ok s) ↔ Dedicated s := by
  rw [Stage.accepts]
  change Form.ordinary = _ ∧ Sealed s ∧ s = s ↔ _
  simp [Sealed,h]

end Reference.Validity.SealLayout
