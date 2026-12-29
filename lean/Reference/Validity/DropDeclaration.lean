import Reference.Validity.DropFields

/-! Check the declaration obligation of values.drop.fields over all
resolved fields of the struct or all its variants. Only a field whose
type is itself a marked parameter is deferred. Method validity, derive
eligibility and impl coherence are separate declaration checks. -/
namespace Reference.Validity.DropDeclaration

-- spec: values.drop.fields types.class.discard.param
inductive Field where
  | markedParameter (binder : Nat)
  | resolved (discard : Bool)

-- spec: values.drop.fields values.drop.discharges
structure Policy where
  explicitLinear : Bool
  written : Bool
  derived : Bool

-- spec: values.drop.fields
structure Input where
  fields : List Field
  policy : Policy

-- spec: values.drop.fields
inductive Choice : Policy → Prop where
  | linear : Choice ⟨true,false,false⟩
  | written : Choice ⟨false,true,false⟩
  | derived : Choice ⟨false,false,true⟩

-- spec: values.drop.fields types.class.discard.param
def triggers : Field → Bool
  | .markedParameter _ => false
  | .resolved discard => !discard

-- spec: values.drop.fields types.class.discard.param
theorem applies (fs : List Field) : fs.any triggers = true ↔ Field.resolved false ∈ fs := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨(_|⟨_|_⟩),m,h⟩ <;> first | exact m | cases h
  · exact fun m => ⟨_,m,rfl⟩

-- spec: values.drop.fields types.class.discard.param
theorem deferred (fs : List Field) (n : Nat) :
    (Field.markedParameter n :: fs).any triggers = fs.any triggers := rfl

-- spec: values.drop.fields
def count (p : Policy) : Nat :=
  p.explicitLinear.toNat + p.written.toNat + p.derived.toNat

-- spec: values.drop.fields
theorem one (p : Policy) : count p = 1 ↔ Choice p := by
  constructor
  · rcases p with ⟨_|_,_|_,_|_⟩ <;> intro h <;> first | constructor | contradiction
  · intro h; cases h <;> rfl

-- spec: values.drop.fields values.drop.discharges
def Compatible (p : Policy) :=
  p.explicitLinear = true → p.written = false ∧ p.derived = false

-- spec: values.drop.fields values.drop.discharges
def compatible (p : Policy) := !(p.explicitLinear && (p.written || p.derived))

-- spec: values.drop.fields values.drop.discharges
theorem exclusive (p : Policy) : compatible p = true ↔ Compatible p := by
  rcases p with ⟨_|_,_|_,_|_⟩ <;> simp [compatible,Compatible]

-- spec: values.drop.fields values.drop.discharges
def Admissible (i : Input) :=
  Compatible i.policy ∧ (Field.resolved false ∈ i.fields → Choice i.policy)

-- spec: values.drop.fields values.drop.discharges
def check (i : Input) : Except Unit Policy :=
  if compatible i.policy && (!i.fields.any triggers || decide (count i.policy = 1))
  then .ok i.policy else .error ()

-- spec: values.drop.fields values.drop.discharges
theorem checked (i : Input) (p : Policy) :
    check i = .ok p ↔ Admissible i ∧ i.policy = p := by
  have guard : (!i.fields.any triggers || decide (count i.policy = 1)) = true ↔
      (Field.resolved false ∈ i.fields → Choice i.policy) := by
    rw [← applies,← one]
    cases i.fields.any triggers <;> simp
  unfold check
  split
  · rename_i h
    rw [Bool.and_eq_true,exclusive,guard] at h
    exact ⟨fun e => ⟨h,Except.ok.inj e⟩,fun e => congrArg Except.ok e.2⟩
  · rename_i h
    rw [Bool.and_eq_true,exclusive,guard] at h
    exact iff_of_false (by intro e; cases e) (fun e => h e.1)

-- spec: values.drop.fields values.drop.discharges
def stage : Stage Input Policy Unit :=
  Stage.ofDecision check (fun i p => Admissible i ∧ i.policy = p) checked

-- spec: values.drop.fields
theorem obligatory (fs : List Field) (p : Policy) (m : Field.resolved false ∈ fs) :
    check ⟨fs,p⟩ = .ok p ↔ Choice p := by
  rw [checked]
  constructor
  · exact fun h => h.1.2 m
  · intro h
    refine ⟨⟨?_,fun _ => h⟩,rfl⟩
    cases h <;> simp [Compatible]

-- spec: values.drop.discharges values.drop.fields
theorem forbidden (fs : List Field) (p : Policy) (mark : p.explicitLinear = true)
    (implementation : p.written = true ∨ p.derived = true) : check ⟨fs,p⟩ = .error () := by
  cases e : check ⟨fs,p⟩ with
  | error u => cases u; rfl
  | ok out =>
    obtain ⟨w,d⟩ := ((checked ..).mp e).1.1 mark
    cases implementation with
    | inl h => exact False.elim (Bool.false_ne_true (w.symm.trans h))
    | inr h => exact False.elim (Bool.false_ne_true (d.symm.trans h))

end Reference.Validity.DropDeclaration
