import Reference.Validity.StructuralDerive

/-! Derive the conditional implementation at declaration time, then
instantiate exactly its field bounds at a concrete use. The header is
the resolved derive request. A composed field type records whether it
has an implementation under the bounds on its generics. -/
namespace Reference.Validity.StructuralRequest
open Reference.Validity.Equivalence DerivedRelation Structural StructuralDerive

-- spec: types.class.structural
inductive Field where
  | parameter (id : Nat)
  | resolved (available : Bool) (uses : List Nat)

-- spec: types.class.structural
def Field.params : Field → List Nat
  | .parameter i => [i]
  | .resolved _ uses => uses

-- spec: types.class.structural
def Field.ready : Field → Bool
  | .parameter _ => true
  | .resolved ok _ => ok

-- spec: types.class.structural
inductive Field.Admitted : Field → Prop where
  | parameter : Admitted (.parameter i)
  | available : Admitted (.resolved true uses)

-- spec: types.class.structural
theorem field_iff (f : Field) : f.ready = true ↔ f.Admitted := by
  constructor
  · cases f with
    | parameter => exact fun _ => .parameter
    | resolved ok uses => cases ok <;> simp [Field.ready]; exact .available
  · intro h; cases h <;> rfl

-- spec: types.class.structural
inductive Origin where
  | derivedRelations | structuralOnly | writtenModel

-- spec: types.class.structural
structure Header (ι : Type) where
  kind : LiteralClass.Kind
  model : Origin
  eq : Bool
  field : ι → Field

variable {ι : Type} (schema : Schema ι)

-- spec: types.class.structural
def Eligible (h : Header ι) : Prop :=
  (h.kind = .structureType ∨ h.kind = .enumeration) ∧ h.model = .derivedRelations ∧
    h.eq = true ∧ ∀ i, (h.field i).Admitted

-- spec: types.class.structural
def requirements (h : Header ι) : List Nat :=
  (schema.root.fields.flatMap (fun i => (h.field i).params)).eraseDups

-- spec: types.class.structural
theorem used (h : Header ι) (n : Nat) :
    n ∈ requirements schema h ↔ ∃ i, n ∈ (h.field i).params := by
  simp [requirements, List.mem_flatMap, schema.compared]

-- spec: types.class.structural
def derive (h : Header ι) : Except Unit (List Nat) :=
  match h.kind, h.model with
  | .structureType, .derivedRelations | .enumeration, .derivedRelations =>
    if h.eq && schema.root.fields.all (fun i => (h.field i).ready)
    then .ok (requirements schema h) else .error ()
  | _, _ => .error ()

-- spec: types.class.structural
theorem derives (h : Header ι) (out : List Nat) :
    derive schema h = .ok out ↔ Eligible h ∧ out = requirements schema h := by
  have each : schema.root.fields.all (fun i => (h.field i).ready) = true ↔
      ∀ i, (h.field i).Admitted := by
    simp [List.all_eq_true, field_iff, schema.compared]
  rcases h with ⟨k,model,eq,f⟩
  cases k <;> cases model <;> simp [derive, Eligible] at *
  all_goals split <;> grind

-- spec: types.class.structural
def stage : Stage (Header ι) (List Nat) Unit :=
  Stage.ofDecision (derive schema) (fun h out => Eligible h ∧ out = requirements schema h)
    (derives schema)

-- spec: types.class.structural
theorem manual (h : Header ι) (given : h.model = .writtenModel) :
    derive schema h = .error () := by
  simp [derive, given]

-- spec: types.class.structural
def Satisfied (h : Header ι) (visible : Nat → Bool) : Prop :=
  ∀ i, ∀ n ∈ (h.field i).params, visible n = true

-- spec: types.class.structural
theorem all_bounds (h : Header ι) (visible : Nat → Bool) :
    (requirements schema h).all visible = true ↔ Satisfied h visible := by
  simp only [List.all_eq_true, used, Satisfied]
  exact ⟨fun all i n m => all n ⟨i,m⟩, fun all n ⟨i,m⟩ => all i n m⟩

variable {R S M : ι → Type} (v : ∀ i, View (R i) (S i) (M i))
    (eq : Whole schema R → Whole schema R → Bool)

/-- When a conditional implementation is available, resolving its
premises supplies Eq and the fields' ordinary Structural laws. -/
-- spec: types.class.structural
structure Context where
  header : Header ι
  visible : Nat → Bool
  parent : Eligible header → Satisfied header visible → Parent (aggregate v schema eq)
  fields : Eligible header → Satisfied header visible → ∀ i, Law (v i)

-- spec: types.class.structural
def specialize (ctx : Context schema v eq) :
    Except Unit (PLift (Law (aggregate v schema eq))) :=
  match ok : derive schema ctx.header with
  | .error _ => .error ()
  | .ok required =>
    if all : required.all ctx.visible then
      let ready := ((derives ..).mp ok).1
      let sat := (all_bounds schema ctx.header ctx.visible).mp (((derives ..).mp ok).2 ▸ all)
      install (aggregate v schema eq)
        ⟨some ⟨ctx.parent ready sat⟩,.proved (identical v schema eq (ctx.fields ready sat))⟩
    else .error ()

-- spec: types.class.structural gen.derive.checked
theorem specializes (ctx : Context schema v eq) (out : PLift (Law (aggregate v schema eq))) :
    specialize schema v eq ctx = .ok out ↔
      Eligible ctx.header ∧ Satisfied ctx.header ctx.visible := by
  unfold specialize
  split <;> rename_i deriv
  · have no : ¬ Eligible ctx.header := by
      intro h
      have good := (derives schema ctx.header _).mpr ⟨h,rfl⟩
      simp [deriv] at good
    simp [no]
  · obtain ⟨eligible,rfl⟩ := (derives ..).mp deriv
    split <;> rename_i all
    · have sat := (all_bounds ..).mp all
      have ok := generated v schema eq (ctx.fields eligible sat) (ctx.parent eligible sat)
      exact iff_of_true ((installs ..).mpr ok) ⟨eligible,sat⟩
    · simp [← all_bounds schema, all]

-- spec: types.class.structural
def instanceStage : Stage (Context schema v eq) (PLift (Law (aggregate v schema eq))) Unit :=
  Stage.ofDecision (specialize schema v eq)
    (fun ctx _ => Eligible ctx.header ∧ Satisfied ctx.header ctx.visible)
    (specializes schema v eq)

-- spec: types.class.structural
def comparisonStage (x y : Whole schema R) : Stage (Context schema v eq) Bool (Sum Unit Unit) :=
  (instanceStage schema v eq).thenDo (Stage.ofDecision
    (fun evidence => Structural.compare (aggregate v schema eq) x y (some evidence))
    (fun _ result => result = true ↔
      (aggregate v schema eq).snap x = (aggregate v schema eq).snap y)
    (fun p b => (compared _ x y (some p) b).trans (and_iff_right (by simp))))

-- spec: types.class.structural
theorem comparison_iff (ctx : Context schema v eq) (x y : Whole schema R) (b : Bool) :
    (comparisonStage schema v eq x y).check ctx = .ok b ↔
      Eligible ctx.header ∧ Satisfied ctx.header ctx.visible ∧
        (b = true ↔ (aggregate v schema eq).snap x = (aggregate v schema eq).snap y) := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨_,⟨ready,sat⟩,same⟩
    exact ⟨ready,sat,same⟩
  · rintro ⟨ready,sat,same⟩
    exact ⟨⟨⟨ctx.parent ready sat, identical v schema eq (ctx.fields ready sat)⟩⟩,
      ⟨ready,sat⟩,same⟩

end Reference.Validity.StructuralRequest
