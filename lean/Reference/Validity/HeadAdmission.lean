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
    (lang : w.lang["model"]? = some tr) :
    replacedModel w (.adt name args) = true ↔ Written w tr name := by
  unfold replacedModel
  change w.lang.get? "model" = some tr at lang
  rw [lang]
  simp only [modelHead, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Written, Array.mem_toList_iff]

/-- The model language item, member, nominal declaration and absence of a
written replacement all matter. The union check is made at admission. -/
-- spec: core.check.impl.founded types.logical.model.structural
def Structural (w : World) (tr member name : String) : Prop :=
  w.lang["model"]? = some tr ∧ modelMember w tr = some member ∧
    ∃ d, w.adts[name]? = some d ∧ hasClass w d.file d.node "Logical" = false ∧ ¬ Written w tr name

-- spec: core.check.impl.founded types.logical.model.structural types.logical.model.replace
theorem structural (w : World) (tr member name : String) (args : List Ty) :
    (structuralSource w (.assoc tr member [.adt name args])).isSome = true ↔ Structural w tr member name := by
  by_cases lang : w.lang["model"]? = some tr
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
    cases data : w.adts[name]? <;> simp [src, data, Bool.or_eq_false_iff]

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
  simp only [SourceHead.model_pattern, ok, ite_true]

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
    | cons _ _ => cases t <;> rw [headNamesAssociated.eq_def]
    | nil => cases t <;> first | exact False.elim (other _ _ rfl) | rw [headNamesAssociated.eq_def]

/-- A head's receiver and every ordinary argument are subject to the
same form check. The diagnostic names the original source occurrence. -/
-- spec: core.check.impl.founded
theorem error (w : World) (i : TraitInstance) (diag : Nat × String × Nat) :
    checkHead w i = .error diag ↔ diag = (i.file,"P0236",i.node) ∧
      ∃ t ∈ i.application.receiver :: i.application.arguments.toList, headNamesAssociated w t = true := by
  unfold checkHead
  split
  · rename_i hit
    have present := List.any_eq_true.mp hit
    simp only [Except.error.injEq, present, and_true]
    exact eq_comm
  · rename_i miss
    have absent := mt List.any_eq_true.mpr miss
    simp only [absent, and_false, reduceCtorEq]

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

/-- Positions examined by this source head-form check. A const array
length is a value. A trait-value binder equality contributes its written
right-hand type. Its left projection is synthesized from the member name. -/
-- spec: core.check.impl.founded
def children : Ty → List Ty
  | .tuple ts | .adt _ ts | .assoc _ _ ts | .trait _ ts | .hidden ts _ => ts
  | .array e _ | .slice e | .ptr e | .snap e | .lent e _ | .entry e _ | .hiddenValue e | .equal _ e => [e]
  | .arrow a b => [a, b]
  | .fnPtr ps r _ | .any ps r => r :: ps
  | _ => []

/-- The form restriction at a single type position. -/
-- spec: core.check.impl.founded
def Here (w : World) : Ty → Prop
  | .assoc tr member ts => ∃ name args, ts = [.adt name args] ∧ Allowed w tr member name
  | _ => True

/-- A path from a head type to a position within the checked forms. -/
-- spec: core.check.impl.founded
inductive Position : Ty → Ty → Prop where
  | root : Position t t
  | child : s ∈ children t → Position s u → Position t u

-- spec: core.check.impl.founded
theorem layer (w : World) (t : Ty) : headNamesAssociated w t = false ↔
    Here w t ∧ ∀ s ∈ children t, headNamesAssociated w s = false := by
  cases t
  case assoc tr member ts =>
    by_cases has : ∃ name args, ts = [.adt name args]
    · obtain ⟨name, args, rfl⟩ := has
      simpa [Here, children] using nominal w tr member name args
    · have fail : ¬ Here w (.assoc tr member ts) := by
        rintro ⟨name, args, eq, _⟩
        exact has ⟨name, args, eq⟩
      rw [ordinary w tr member ts (fun name args eq => has ⟨name, args, eq⟩)]
      simp [fail]
  all_goals rw [headNamesAssociated.eq_def]
  all_goals simp [Here, children, List.any_eq_false,
    Bool.or_eq_false_iff, and_comm]

-- spec: core.check.impl.founded
theorem all_positions (w : World) (t : Ty) : headNamesAssociated w t = false ↔
    ∀ u, Position t u → Here w u := by
  rw [layer]
  constructor
  · rintro ⟨atRoot, kids⟩ u path
    cases path with
    | root => exact atRoot
    | child m path => exact (all_positions w _).mp (kids _ m) _ path
  · intro h
    exact ⟨h _ .root, fun s m => (all_positions w s).mpr (fun u path => h u (.child m path))⟩
termination_by sizeOf t
decreasing_by
  all_goals
    have smaller (t s : Ty) (m : s ∈ children t) : sizeOf s < sizeOf t := by
      cases t <;> simp [children] at m
      case arrow => rcases m with h | h <;> subst s <;> simp_wf <;> omega
      case fnPtr | any =>
        rcases m with h | h
        · subst s; simp_wf <;> omega
        · have bound := List.sizeOf_lt_of_mem h
          simp_wf
          omega
      all_goals first
        | (subst s; simp_wf <;> omega)
        | (have bound := List.sizeOf_lt_of_mem m; simp_wf; omega)
    exact smaller _ _ (by assumption)

/-- The resolved implementation is valid exactly when every position
of its receiver and arguments satisfies the form restriction. -/
-- spec: core.check.impl.founded
def Valid (w : World) (i : TraitInstance) : Prop :=
  ∀ t ∈ i.application.receiver :: i.application.arguments.toList,
    ∀ u, Position t u → Here w u

-- spec: core.check.impl.founded
theorem admits (w : World) (i : TraitInstance) : checkHead w i = .ok () ↔ Valid w i := by
  unfold checkHead Valid
  simp only [← all_positions]
  split
  · rename_i hit
    obtain ⟨t, inside, bad⟩ := List.any_eq_true.mp hit
    simp only [reduceCtorEq, false_iff]
    intro good
    rw [good t inside] at bad
    contradiction
  · rename_i miss
    simp only [true_iff]
    intro t inside
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr miss) t inside)

/-- Exact success and source-located rejection of the production gate
on the entire head, before any instance query is run. -/
-- spec: core.check.impl.founded
def stage (w : World) : Stage TraitInstance Unit (Nat × String × Nat) where
  valid i _ := Valid w i
  rejects i d := d = (i.file, "P0236", i.node) ∧ ¬ Valid w i
  check := checkHead w
  accepts i u := by cases u; exact admits w i
  errors i d := by
    rw [error, ← admits]
    unfold checkHead
    split
    · rename_i hit
      simp only [List.any_eq_true.mp hit, reduceCtorEq, not_false_eq_true]
    · rename_i miss
      simp only [mt List.any_eq_true.mpr miss, not_true_eq_false]

/-- A concrete rejecting position can be recovered from any diagnostic
of this gate, and every such position forces this exact diagnostic. -/
-- spec: core.check.impl.founded
theorem rejects_at (w : World) (i : TraitInstance) (d : Nat × String × Nat) :
    checkHead w i = .error d ↔ d = (i.file, "P0236", i.node) ∧
      ∃ t ∈ i.application.receiver :: i.application.arguments.toList,
        ∃ u, Position t u ∧ ¬ Here w u := by
  classical
  change (stage w).check i = .error d ↔ _
  rw [(stage w).errors]
  change (_ ∧ ¬ Valid w i) ↔ _
  simp only [Valid, Classical.not_forall, exists_prop]

/-- Every invalid position in a registered declaration reaches the
source diagnostics, including positions within trait arguments. -/
-- spec: core.check.impl.founded gen.impl.no-specialization
theorem forbidden_position (w : World) (tb : Founded.Tables) (ix : Nat) (inside : ix < w.instances.size)
    (t u : Ty) (root : t ∈ w.instances[ix]!.application.receiver :: w.instances[ix]!.application.arguments.toList)
    (path : Position t u) (forbidden : ¬ Here w u) :
    (w.instances[ix]!.file, "P0236", w.instances[ix]!.node) ∈ (Founded.prepare w tb).2.toList :=
  reported w tb ix inside _ ((rejects_at w _ _).mpr ⟨rfl, t, root, u, path, forbidden⟩)

end Reference.Validity.HeadAdmission
