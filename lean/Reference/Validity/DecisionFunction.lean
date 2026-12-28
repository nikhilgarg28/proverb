import Reference.Validity.DecisionRun

/-! An index identifies the resolved formula in its outer environment.
The argument tuple can vary without changing which methods were selected.
A range endpoint evaluated in the outer environment can vary with the
index. Validity speaks only about the specified plan and proposition. -/
namespace Reference.Validity.DecisionFunction
open DecisionScan DecisionForm DecisionInput DecisionRun DecisionFact

-- spec: logic.decide.decider logic.decide
structure Family (I X : Type) where
  resolve : I → Resolve
  scope : I → Scope
  form : I → Form
  claim : I → X → Prop
  term : ∀ i x, Term (resolve i) (scope i) (form i) (claim i x)

variable {I X : Type} (src : Family I X) (i : I)

-- spec: logic.decide.decider logic.decide
def generate : Except Error (Program × (X → Bool)) :=
  match h : compile (src.resolve i) (src.scope i) (src.form i) with
  | .error e => .error e
  | .ok program =>
    let ok := (checked ..).mpr ⟨program,h⟩
    .ok (program,fun x => (run (src.term i x) ok).result)

-- spec: logic.decide.decider logic.decide
def Valid (out : Program × (X → Bool)) :=
  out.1.source = src.form i ∧
    Plan (src.resolve i) (requests (src.scope i) (src.form i)) out.1.decisions ∧
    ∀ x, out.2 x = true ↔ src.claim i x

-- spec: logic.decide.decider logic.decide
theorem generated (out : Program × (X → Bool)) :
    generate src i = .ok out ↔ Valid src i out := by
  constructor
  · unfold generate
    split
    · intro bad; contradiction
    · rename_i program h
      rintro ok
      cases ok
      have valid := (compiled ..).mp h
      exact ⟨valid.1,valid.2,fun x => (run (src.term i x) ((checked ..).mpr ⟨_,h⟩)).correct⟩
  · rcases out with ⟨program,answer⟩
    rintro ⟨source,plan,correct⟩
    have yes := (compiled ..).mpr ⟨source,plan⟩
    unfold generate
    split
    · rename_i err no
      rw [yes] at no
      contradiction
    · rename_i out eq
      obtain rfl := Except.ok.inj (eq.symm.trans yes)
      apply congrArg (fun d => Except.ok (out,d))
      funext x
      exact Bool.eq_iff_iff.mpr
        ((run (src.term i x) ((checked ..).mpr ⟨_,eq⟩)).correct.trans (correct x).symm)

-- spec: logic.decide.decider logic.decide
theorem failure (e : Error) :
    generate src i = .error e ↔
      Rejects (src.resolve i) (requests (src.scope i) (src.form i)) e := by
  rw [← diagnostic]
  unfold generate
  split <;> simp_all

-- spec: logic.decide.decider logic.decide
def stage : Stage I (Program × (X → Bool)) Error :=
  ⟨Valid src,fun a => Rejects (src.resolve a) (requests (src.scope a) (src.form a)),
    generate src,generated src,failure src⟩

-- spec: logic.decide.decider logic.decide.forms
theorem available :
    (∃ out, generate src i = .ok out) ↔
      Checked (src.resolve i) (src.scope i) (src.form i) := by
  rw [checked]
  unfold generate
  split <;> simp_all

-- spec: logic.decide.decider logic.decide logic.decide.facts
theorem result (out : Program × (X → Bool)) (ok : generate src i = .ok out) (x : X) (b : Bool) :
    out.2 x = b ↔ (Fact.mk (src.claim i x) b).holds :=
  both (((generated ..).mp ok).2.2 x) b

end Reference.Validity.DecisionFunction
