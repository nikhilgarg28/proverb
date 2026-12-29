import Reference.Validity.JoinValue

/-! Emit equations in the canonical order of join places. Retain
the original orientation of the two jumps regardless of which
predecessor the elaborator visited first. -/
namespace Reference.Validity.JoinValuePlan
open JoinValue VersionPath

variable (i : Input)

-- spec: elab.join.value
inductive Emits : List Place → List Equation → Prop where
  | nil : Emits [] []
  | skip : (¬ ∃ e, Given i p e) → Emits ps es → Emits (p::ps) es
  | send : Given i p e → Emits ps es → Emits (p::ps) (e::es)

-- spec: elab.join.value
def emit (ps : List Place) := ps.filterMap (equation i)

-- spec: elab.join.value
theorem emitted (ps : List Place) (es : List Equation) : emit i ps = es ↔ Emits i ps es := by
  constructor
  · rintro rfl
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      rw [emit,List.filterMap_cons]
      cases h : equation i p with
      | none => exact .skip ((absent ..).mp h) ih
      | some e => exact .send ((exact_equation ..).mp h) ih
  · intro h
    induction h with
    | nil => rfl
    | skip a _ ih => rw [emit,List.filterMap_cons,(absent ..).mpr a]; exact ih
    | send a _ ih =>
      rw [emit,List.filterMap_cons,(exact_equation ..).mpr a]
      exact congrArg _ ih

-- spec: elab.join.value
def stage : Stage (List Place) (List Equation) Unit :=
  Stage.ofDecision (fun ps => Except.ok (ε := Unit) (emit i ps))
    (Emits i) (fun ps es => by rw [Except.ok.injEq,emitted])

-- spec: elab.join.value
theorem listed (ps : List Place) (e : Equation) :
    e ∈ emit i ps ↔ e.subject.1 ∈ ps ∧ Given i e.subject.1 e := by
  rw [emit,List.mem_filterMap]
  constructor
  · rintro ⟨p,m,h⟩
    have ok := (exact_equation ..).mp h
    obtain ⟨_,_,_,_,_,_,_,name,_⟩ := ok
    have key : e.subject.1 = p := congrArg Prod.fst name
    rw [key]
    exact ⟨m,(exact_equation ..).mp h⟩
  · exact fun h => ⟨_,h.1,(exact_equation ..).mpr h.2⟩

-- spec: elab.join.value
theorem stable (ps : List Place) (order : ∀ p ∈ ps, equation i p = equation j p) :
    emit i ps = emit j ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun p m => order p (.tail _ m))
    unfold emit at tail ⊢
    rw [List.filterMap_cons,List.filterMap_cons,order x List.mem_cons_self,tail]

-- spec: elab.join.value
theorem reordered (ps : List Place) (a b : Jump) (xs ys : List Place)
    (left : ∀ p, p ∈ a.written ↔ p ∈ xs)
    (right : ∀ p, p ∈ b.written ↔ p ∈ ys) :
    emit { i with yes := some a, no := some b } ps =
    emit { i with yes := some {a with written := xs}, no := some {b with written := ys} } ps := by
  apply stable
  intro p _
  simp [equation,left,right]

-- spec: elab.join.value
theorem unique (ps : List Place) (x y : Equation)
    (a : x ∈ emit i ps) (b : y ∈ emit i ps) (same : x.subject.1 = y.subject.1) : x = y := by
  have h := (exact_equation ..).mpr ((listed ..).mp a).2
  rw [same] at h
  exact Option.some.inj (h.symm.trans ((exact_equation ..).mpr ((listed ..).mp b).2))

end Reference.Validity.JoinValuePlan
