import Reference.Validity.EquivalenceStage
import Reference.Validity.StructuralRequest

/-! At the implementation boundary the input has been expanded. Origin
stays available for diagnostics but never discharges an obligation. -/
namespace Reference.Validity.CheckedDerive
open Reference.Validity.Equivalence DerivedRelation Structural StructuralDerive

-- spec: gen.derive.checked
inductive Source where
  | written | generated

variable {I O E : Type}

-- spec: gen.derive.checked
def stage (ordinary : Stage I O E) : Stage (Source × I) O E where
  valid input := ordinary.valid input.2
  rejects input := ordinary.rejects input.2
  check input := ordinary.check input.2
  accepts input := ordinary.accepts input.2
  errors input := ordinary.errors input.2

-- spec: gen.derive.checked
theorem uniform (ordinary : Stage I O E) (i : I) (o : O) (e : E) :
    (stage ordinary).check (.generated,i) = (stage ordinary).check (.written,i) ∧
    ((stage ordinary).valid (.generated,i) o ↔ ordinary.valid i o) ∧
    ((stage ordinary).rejects (.generated,i) e ↔ ordinary.rejects i e) :=
  ⟨rfl,Iff.rfl,Iff.rfl⟩

variable {ι : Type} (schema : Schema ι)
    (wanted parents : Site → Level → Prop) (available : ι → Level → Prop)
    (existing : Level → Prop)

-- spec: gen.derive.model.relations gen.derive.exact-equiv
theorem structural (l : Level) :
    ModelEvidence (Generates schema wanted parents available .structuralModel)
      existing .structural l ↔
    wanted .structuralModel l ∧
      (∀ p, parentOf l = some p → parents .structuralModel p) ∧ ∀ i, available i l :=
  (model_evidence ..).trans (generates_iff ..)

-- spec: gen.derive.model.relations gen.derive.exact-equiv
theorem omitted (absent : ¬ wanted .structuralModel .partialEquiv) :
    ¬ ModelEvidence (Generates schema wanted parents available .structuralModel)
      existing .structural .partialEquiv :=
  no_structural_relation schema wanted parents available existing absent

-- spec: gen.derive.model.relations gen.derive.exact-equiv
theorem delegates (l : Level) :
    ModelEvidence (Generates schema wanted parents available .structuralModel)
      existing .handwritten l ↔ existing l :=
  model_evidence ..

-- spec: gen.derive.model.relations gen.derive.checked
theorem members {A : ι → Type} (r : ∀ i, A i → A i → Prop) (l : Level)
    (h : ModelEvidence (Generates schema wanted parents available .structuralModel)
      existing .structural l) (fields : ∀ i, available i l → l.Laws (r i)) :
    Declared (α := Whole schema A) (Related r) l := by
  cases h with
  | generated ok => exact generated_members schema ok fields

-- spec: gen.derive.model.relations gen.derive.exact-equiv
theorem installed {A : ι → Type} {r : ∀ i, A i → A i → Prop}
    (q : EquivalenceStage.Query schema r) (site : q.site = .structuralModel)
    (entry : EquivalenceStage.Entry (EquivalenceStage.Rel schema r)) :
    EquivalenceStage.install q = .ok entry ↔
      ModelEvidence (Generates schema (fun s l => q.requested s l = true)
        (fun s l => q.parent s l = true) (fun i l => q.component i l = true)
        .structuralModel) existing .structural q.level ∧ entry.val = q.level := by
  rw [EquivalenceStage.install_iff, model_evidence, EquivalenceStage.Query.Eligible, site]

variable {R S M : Type} (v : View R S M)

/-- An implementation of PartialEq needs both the model's partial
equivalence and an agreement proof for its runtime method. -/
-- spec: gen.derive.checked gen.std
def Partial : Prop := PartialLaws v.rel ∧ Agrees v

-- spec: gen.derive.checked gen.std
def submit : Body (Partial v) → Except Unit (PLift (Partial v))
  | .proved p => .ok ⟨p⟩
  | _ => .error ()

-- spec: gen.derive.checked gen.std
theorem submitted (b : Body (Partial v)) (out : PLift (Partial v)) :
    submit v b = .ok out ↔ Supplies b := by
  cases b <;> cases out <;> simp [submit]
  all_goals first | exact fun h => nomatch h | exact .proved _

-- spec: gen.derive.checked
def checkStage : Stage (Source × Body (Partial v)) (PLift (Partial v)) Unit :=
  stage (Stage.ofDecision (submit v) (fun b _ => Supplies b) (submitted v))

-- spec: gen.derive.checked gen.std
theorem possible (src : Source) :
    (∃ b out, (checkStage v).check (src,b) = .ok out) ↔ Partial v :=
  ⟨fun ⟨_,p,_⟩ => p.down, fun p => ⟨.proved p,⟨p⟩,rfl⟩⟩

-- spec: gen.derive.checked gen.std
theorem failed (src : Source) (b : Body (Partial v)) :
    (checkStage v).check (src,b) = .error () ↔ ¬ Supplies b := by
  change (submit v b).mapError (fun _ => ()) = .error () ↔ _
  cases b <;> simp [submit, Except.mapError]
  all_goals first | exact fun h => nomatch h | exact .proved _

-- spec: gen.derive.checked gen.derive.model.relations
theorem matching {X Y Z : ι → Type} (parts : ∀ i, View (X i) (Y i) (Z i))
    (eq : Whole schema X → Whole schema X → Bool) (fields : ∀ i, Partial (parts i)) :
    (∃ b out, (checkStage (aggregate parts schema eq)).check (.generated,b) = .ok out) ↔
      ∀ a b, eq a b = true ↔ Related (fun i x y => (parts i).eq x y = true) a b := by
  rw [possible]
  refine (and_iff_right (show PartialLaws (aggregate parts schema eq).rel from
    partial_members (fun i => (fields i).1))).trans ?_
  exact agreement parts schema eq (fun i => (fields i).2)

-- spec: gen.derive.checked types.class.structural
def vector (compareCapacity : Bool) : View (List Nat × Nat) (List Nat × Nat) (List Nat) :=
  ⟨id,Prod.fst,Eq,fun a b => decide (a.1 = b.1) && (!compareCapacity || decide (a.2 = b.2))⟩

-- spec: gen.derive.checked types.class.structural
theorem capacity (src : Source) (b : Body (Partial (vector true))) :
    (checkStage (vector true)).check (src,b) = .error () := by
  rw [failed]
  intro ok
  cases ok with
  | proved h =>
    have bad := (h.2 ([],0) ([],1)).mpr rfl
    cases bad

-- spec: gen.derive.checked types.class.structural
theorem payload :
    Parent (vector false) ∧ (∃ b out, (checkStage (vector false)).check (.written,b) = .ok out)
      ∧ ¬ Law (vector false) := by
  have p : Parent (vector false) :=
    ⟨(EquivalenceLibrary.from_coincidence (fun _ _ => Iff.rfl)).toEquivLaws,by intro a b; simp [vector]⟩
  exact ⟨p,(possible ..).mpr ⟨p.relation.toPartialLaws,p.contract⟩,
    forgotten _ ([],0) ([],1) (by decide) rfl⟩

end Reference.Validity.CheckedDerive
