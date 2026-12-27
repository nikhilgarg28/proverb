import Reference.Validity.Equivalence

/-! A logical algebraic datatype, or the structural model of a runtime
datatype, is a sum of products of compared fields. A recursive occurrence
refers to the same datatype. Values are finite. The index type lists the
compared components; a schema accounts for each index in its body. -/
namespace Reference.Validity.DerivedRelation
open Reference.Validity.Equivalence

-- spec: gen.derive.exact-equiv
inductive Shape (ι : Type) where
  | empty
  | unit
  | field (i : ι)
  | pair (left right : Shape ι)
  | either (left right : Shape ι)
  | recur

-- spec: gen.derive.exact-equiv
def Shape.fields : Shape ι → List ι
  | .field i => [i]
  | .pair l r | .either l r => l.fields ++ r.fields
  | _ => []

-- spec: gen.derive.exact-equiv
structure Schema (ι : Type) where
  root : Shape ι
  compared : ∀ i, i ∈ root.fields

-- spec: gen.derive.exact-equiv
inductive Value (A : ι → Type) (root : Shape ι) : Shape ι → Type where
  | unit : Value A root .unit
  | field (v : A i) : Value A root (.field i)
  | pair : Value A root l → Value A root r → Value A root (.pair l r)
  | left : Value A root l → Value A root (.either l r)
  | right : Value A root r → Value A root (.either l r)
  | roll : Value A root root → Value A root .recur

/-- Only equal variants compare. Every component in their product must
compare using that component's own relation. -/
-- spec: gen.derive.exact-equiv
inductive Related {A : ι → Type} (r : ∀ i, A i → A i → Prop) {root : Shape ι} :
    {c : Shape ι} → Value A root c → Value A root c → Prop where
  | unit : Related r .unit .unit
  | field : r i x y → Related r (.field x) (.field y)
  | pair : Related r x y → Related r a b → Related r (.pair x a) (.pair y b)
  | left : Related r x y → Related r (.left (r := other) x) (.left y)
  | right : Related r x y → Related r (.right (l := other) x) (.right y)
  | roll : Related r x y → Related r (.roll x) (.roll y)

variable {A : ι → Type} {r : ∀ i, A i → A i → Prop} {root c : Shape ι}

-- spec: gen.derive.exact-equiv gen.std.logical.laws
theorem symmetric (law : ∀ i, PartialLaws (r i)) {a b : Value A root c}
    (h : Related r a b) : Related r b a := by
  induction h with
  | unit => exact .unit
  | field h => exact .field ((law _).symm _ _ h)
  | pair _ _ ih jh => exact .pair ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | roll _ ih => exact .roll ih

-- spec: gen.derive.exact-equiv gen.std.logical.laws
theorem transitive (law : ∀ i, PartialLaws (r i)) {a b : Value A root c}
    (ab : Related r a b) : ∀ {d}, Related r b d → Related r a d := by
  induction ab with
  | unit => intro d h; cases h; exact .unit
  | field h => intro d bc; cases bc with | field h' => exact .field ((law _).trans _ _ _ h h')
  | pair _ _ ih jh => intro d bc; cases bc with | pair x y => exact .pair (ih x) (jh y)
  | left _ ih => intro d bc; cases bc with | left x => exact .left (ih x)
  | right _ ih => intro d bc; cases bc with | right x => exact .right (ih x)
  | roll _ ih => intro d bc; cases bc with | roll x => exact .roll (ih x)

-- spec: gen.derive.exact-equiv gen.std.logical.refl
theorem reflexive (law : ∀ i, EquivLaws (r i)) (a : Value A root c) : Related r a a := by
  induction a with
  | unit => exact .unit
  | field x => exact .field ((law _).refl x)
  | pair _ _ ih jh => exact .pair ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | roll _ ih => exact .roll ih

-- spec: gen.derive.exact-equiv gen.std.exact-equiv
theorem faithful (law : ∀ i, ExactLaws (r i)) {a b : Value A root c}
    (h : Related r a b) : a = b := by
  induction h with
  | unit => rfl
  | field h => exact congrArg Value.field ((law _).exact _ _ h)
  | pair _ _ ih jh => cases ih; cases jh; rfl
  | left _ ih => cases ih; rfl
  | right _ ih => cases ih; rfl
  | roll _ ih => cases ih; rfl

-- spec: gen.derive.exact-equiv gen.std.logical.laws
theorem partial_members (law : ∀ i, PartialLaws (r i)) :
    PartialLaws (α := Value A root c) (Related r) :=
  ⟨fun _ _ => symmetric law, fun _ _ _ h => transitive law h⟩

-- spec: gen.derive.exact-equiv gen.std.logical.refl
theorem equiv_members (law : ∀ i, EquivLaws (r i)) :
    EquivLaws (α := Value A root c) (Related r) :=
  ⟨partial_members (fun i => (law i).toPartialLaws), reflexive law⟩

-- spec: gen.derive.exact-equiv gen.std.exact-equiv
theorem exact_members (law : ∀ i, ExactLaws (r i)) :
    ExactLaws (α := Value A root c) (Related r) :=
  ⟨equiv_members (fun i => (law i).toEquivLaws), fun _ _ => faithful law⟩

/-- The outer derive on a logical declaration and the inner model derive
on a runtime declaration install evidence at different types. -/
-- spec: gen.derive.exact-equiv
inductive Site where
  | logicalType | structuralModel
  deriving DecidableEq

-- spec: gen.derive.exact-equiv
def parentOf : Level → Option Level
  | .partialEquiv => none
  | .equiv => some .partialEquiv
  | .exactEquiv => some .equiv

/-- `requested` records the listed derives. `parents` records resolution
of the required supertrait at that site. A payload with a mathematically
exact relation still needs visible trait evidence. -/
-- spec: gen.derive.exact-equiv
def Generates (schema : Schema ι) (requested : Site → Level → Prop)
    (parents : Site → Level → Prop) (available : ι → Level → Prop) (site : Site) (level : Level) : Prop :=
  requested site level ∧ (∀ p, parentOf level = some p → parents site p) ∧
    ∀ i ∈ schema.root.fields, available i level

-- spec: gen.derive.exact-equiv
theorem generates_iff (schema : Schema ι) (requested parents : Site → Level → Prop)
    (available : ι → Level → Prop) (site : Site) (level : Level) :
    Generates schema requested parents available site level ↔
      requested site level ∧ (∀ p, parentOf level = some p → parents site p) ∧ ∀ i, available i level := by
  exact ⟨fun ⟨req, sup, each⟩ => ⟨req, sup, fun i => each i (schema.compared i)⟩,
    fun ⟨req, sup, each⟩ => ⟨req, sup, fun i _ => each i⟩⟩

-- spec: gen.derive.exact-equiv gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
theorem generated_members (schema : Schema ι) {wanted parents : Site → Level → Prop}
    {available : ι → Level → Prop} {site : Site} {l : Level}
    (h : Generates schema wanted parents available site l)
    (evidence : ∀ i, available i l → l.Laws (r i)) :
    Declared (α := Value A schema.root schema.root) (Related r) l := by
  have each := ((generates_iff ..).mp h).2.2
  apply (declarations _ _).mpr
  cases l with
  | partialEquiv => exact partial_members (fun i => evidence i (each i))
  | equiv => exact equiv_members (fun i => evidence i (each i))
  | exactEquiv => exact exact_members (fun i => evidence i (each i))

/-- A hand-written model delegates to its model type's existing instances.
For a structural model the derive controls the generated relation. -/
-- spec: gen.derive.exact-equiv
inductive ModelKind where
  | structural | handwritten

-- spec: gen.derive.exact-equiv
inductive ModelEvidence (structural manual : Level → Prop) : ModelKind → Level → Prop where
  | generated : structural l → ModelEvidence structural manual .structural l
  | existing : manual l → ModelEvidence structural manual .handwritten l

-- spec: gen.derive.exact-equiv
theorem model_evidence (s m : Level → Prop) (kind : ModelKind) (l : Level) :
    ModelEvidence s m kind l ↔ (match kind with
      | .structural => s l
      | .handwritten => m l) := by
  cases kind <;> constructor
  · intro h; cases h; assumption
  · exact .generated
  · intro h; cases h; assumption
  · exact .existing

-- spec: gen.derive.exact-equiv
theorem no_structural_relation (schema : Schema ι) (wanted parents : Site → Level → Prop)
    (available : ι → Level → Prop) (manual : Level → Prop) (noneRequested : ¬ wanted .structuralModel .partialEquiv) :
    ¬ ModelEvidence (Generates schema wanted parents available .structuralModel) manual .structural .partialEquiv :=
  fun h => noneRequested (((model_evidence ..).mp h).1)

/-- Classification of the resolved declaration. A self occurrence is
represented by Shape.recur. A mutually recursive group needs written
members. A custom relation does not request generated structural proofs. -/
-- spec: gen.derive.exact-equiv
inductive Input (ι : Type) where
  | structural (schema : Schema ι)
  | mutuallyRecursive
  | handwrittenRelation

-- spec: gen.derive.exact-equiv
def Input.Derives (input : Input ι) (wanted parents : Site → Level → Prop)
    (available : ι → Level → Prop) (site : Site) (l : Level) : Prop :=
  match input with
  | .structural s => Generates s wanted parents available site l
  | .mutuallyRecursive | .handwrittenRelation => False

-- spec: gen.derive.exact-equiv
theorem derive_inputs (input : Input ι) (w p : Site → Level → Prop) (a : ι → Level → Prop)
    (site : Site) (l : Level) :
    input.Derives w p a site l ↔ ∃ s, input = .structural s ∧ Generates s w p a site l := by
  cases input <;> simp [Input.Derives]

end Reference.Validity.DerivedRelation
