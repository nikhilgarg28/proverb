import Reference.Check
import Reference.Validity.SourceHead

/-! Source admission of projections in implementation heads (RFCs 0044
and 0072). The judgment ranges over the resolved type positions visited
by the form check. It can be used before any recursive trait query. -/
namespace Reference.Validity.HeadAdmission
open Reference.Types
open Reference.Types.Founded (headNamesAssociated checkHead)

/-- A model is structural only in the absence of a written implementation
for this nominal head, at any type arguments. -/
-- spec: types.logical.model.replace core.check.impl.founded
def Written (w : World) (tr name : String) : Prop :=
  ∃ i ∈ w.instances.toList, i.application.key = tr ∧
    modelHead i.application.receiver = some ("adt " ++ name)

-- spec: types.logical.model.replace core.check.impl.founded
theorem replacement (w : World) (tr name : String) (args : List Ty)
    (lang : w.lang.get? "model" = some tr) :
    replacedModel w (.adt name args) = true ↔ Written w tr name := by
  simp [replacedModel, modelHead, lang, Written, Array.any_eq_true, Array.mem_toList_iff]

/-- The model language item, member, nominal declaration and absence of a
written replacement all matter. The union check is made at admission. -/
-- spec: core.check.impl.founded types.logical.model.structural
def Structural (w : World) (tr member name : String) : Prop :=
  w.lang.get? "model" = some tr ∧ modelMember w tr = some member ∧
    ∃ d, w.adts[name]? = some d ∧ hasClass w d.file d.node "Logical" = false ∧ ¬ Written w tr name

-- spec: core.check.impl.founded types.logical.model.structural types.logical.model.replace
theorem structural (w : World) (tr member name : String) (args : List Ty) :
    (structuralSource w (.assoc tr member [.adt name args])).isSome = true ↔ Structural w tr member name := by
  by_cases lang : w.lang.get? "model" = some tr
  · have written := replacement w tr name args lang
    by_cases own : modelMember w tr = some member
    · cases decl : w.adts[name]? with
      | none => simp [Structural, structuralSource, lang, own, decl, guard]
      | some d =>
        cases rep : replacedModel w (.adt name args) <;>
          cases mark : hasClass w d.file d.node "Logical" <;>
          simp_all [Structural, structuralSource, guard]
    · simp [Structural, structuralSource, lang, own, guard]
  · simp [Structural, structuralSource, lang, guard]

/-- Declaration-side eligibility of a projection. The registered source
data declarations have struct, enum or union kind. -/
-- spec: core.check.impl.founded types.logical.model.structural
def Allowed (w : World) (tr member name : String) : Prop :=
  Structural w tr member name ∧ ∀ d, w.adts[name]? = some d → d.kind ≠ "UnionItem"

/-- A model cannot hide a forbidden projection nested in its nominal
arguments. This theorem gives both answers of the real admission check. -/
-- spec: core.check.impl.founded types.logical.model.structural
theorem nominal (w : World) (tr member name : String) (args : List Ty) :
    headNamesAssociated w (.assoc tr member [.adt name args]) = false ↔
      Allowed w tr member name ∧ headNamesAssociated w (.adt name args) = false := by
  rw [headNamesAssociated.eq_def w (.assoc tr member [.adt name args])]
  unfold Allowed
  rw [← structural w tr member name args]
  cases src : structuralSource w (.assoc tr member [.adt name args]) <;>
    cases data : w.adts[name]? <;> simp [Bool.or_eq_false_iff]

-- spec: core.check.impl.founded types.logical.model.replace
theorem replaced_head (w : World) (tr member name : String) (args : List Ty)
    (written : Written w tr name) :
    headNamesAssociated w (.assoc tr member [.adt name args]) = true := by
  cases result : headNamesAssociated w (.assoc tr member [.adt name args]) with
  | true => rfl
  | false =>
    obtain ⟨⟨⟨_, _, _, _, _, absent⟩, _⟩, _⟩ := (nominal w tr member name args).mp result
    exact False.elim (absent written)

/-- A model admitted at this check enters coherence with its written
nominal type inside the structural-model constructor. -/
-- spec: core.check.impl.founded gen.impl.coherence types.logical.model.structural
theorem admitted_pattern (w : World) (tr member name : String) (args : List Ty)
    (admitted : headNamesAssociated w (.assoc tr member [.adt name args]) = false) :
    headPatternFor w .coherence (.assoc tr member [.adt name args]) =
      (headPatternFor w .coherence (.adt name args)).map fun p => .node "structural-model" [p] := by
  have ok := (structural w tr member name args).mpr ((nominal w tr member name args).mp admitted).1.1
  rw [SourceHead.model_pattern, if_pos ok]

/-- An ordinary associated type, even if it has a known definition, is
not a legal structural model at a head. -/
-- spec: core.check.impl.founded
theorem ordinary (w : World) (tr member : String) (ts : List Ty)
    (other : ∀ name args, ts ≠ [.adt name args]) :
    headNamesAssociated w (.assoc tr member ts) = true := by
  cases ts with
  | nil => rw [headNamesAssociated.eq_def]
  | cons t ts =>
    cases ts with
    | cons _ _ => rw [headNamesAssociated.eq_def]
    | nil => cases t <;> first | exact False.elim (other _ _ rfl) | rw [headNamesAssociated.eq_def]

/-- A head's receiver and every ordinary argument are subject to the
same form check. The diagnostic names the original source occurrence. -/
-- spec: core.check.impl.founded
theorem error (w : World) (i : TraitInstance) (diag : Nat × String × Nat) :
    checkHead w i = .error diag ↔ diag = (i.file,"P0236",i.node) ∧
      ∃ t ∈ i.application.receiver :: i.application.arguments.toList, headNamesAssociated w t = true := by
  unfold checkHead
  split <;> rename_i hit <;> simp_all [List.any_eq_true, eq_comm]

/-- A failed head check precedes all bounds, member defaults and
associated definitions, on any prepared declaration tables. -/
-- spec: core.check.impl.founded
theorem instance_error (w : World) (tb : Founded.Tables) (ix : Nat) (diag : Nat × String × Nat)
    (bad : checkHead w w.instances[ix]! = .error diag) :
    Founded.checkInstance w tb ix = (#[diag], []) := by
  simp [Founded.checkInstance, bad]

-- spec: core.check.impl.founded gen.impl.no-specialization
theorem reported (w : World) (tb : Founded.Tables) (ix : Nat) (inside : ix < w.instances.size)
    (diag : Nat × String × Nat) (bad : checkHead w w.instances[ix]! = .error diag) :
    diag ∈ (Founded.prepare w tb).2.toList := by
  change diag ∈ (((List.range w.instances.size).map (Founded.checkInstance w tb)).flatMap (·.1.toList))
  apply List.mem_flatMap.mpr
  refine ⟨Founded.checkInstance w tb ix, List.mem_map.mpr ⟨ix, List.mem_range.mpr inside, rfl⟩, ?_⟩
  simp [instance_error w tb ix diag bad]

/-- Complete stage for the structural model decision at one projected
head, given the admission status of its inner nominal arguments. -/
-- spec: core.check.impl.founded types.logical.model.structural
def stage (w : World) (tr member name : String) : Stage (List Ty) Unit Unit where
  valid args _ := Allowed w tr member name ∧ headNamesAssociated w (.adt name args) = false
  rejects args _ := ¬ (Allowed w tr member name ∧ headNamesAssociated w (.adt name args) = false)
  check args := if headNamesAssociated w (.assoc tr member [.adt name args]) then .error () else .ok ()
  accepts args u := by
    cases u
    rw [← nominal]
    cases headNamesAssociated w (.assoc tr member [.adt name args]) <;> decide
  errors args u := by
    cases u
    rw [← nominal]
    cases headNamesAssociated w (.assoc tr member [.adt name args]) <;> decide

end Reference.Validity.HeadAdmission
