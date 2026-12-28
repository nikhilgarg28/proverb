import Reference.Validity.DecisionFunction
import Reference.Validity.LogicalIf

/-! A logical occurrence lowers to a call at the actual argument tuple.
Its observable value is a boolean. The hidden proof in the guard lets
the existing conditional judgment recover the signed proposition. -/
namespace Reference.Validity.DecisionUse
open DecisionFunction DecisionFact DecisionForm DecisionScan

-- spec: logic.decide
inductive Mode where
  | logical | runtime

-- spec: logic.decide
inductive Fault where
  | placement
  | part (err : Error)

variable {I X : Type} (src : Family I X)

-- spec: logic.decide logic.decide.decider
def lower (input : Mode × I × X) : Except Fault (Program × Guard) :=
  match input with
  | (.runtime,_,_) => .error .placement
  | (.logical,i,x) =>
    match h : generate src i with
    | .error e => .error (.part e)
    | .ok (plan,d) =>
      .ok (plan,.decision (src.claim i x) ⟨d x,((generated ..).mp h).2.2 x⟩)

-- spec: logic.decide logic.decide.decider
def Admissible (input : Mode × I × X) (out : Program × Guard) :=
  input.1 = .logical ∧
    out.1.source = src.form input.2.1 ∧
    Plan (src.resolve input.2.1) (requests (src.scope input.2.1) (src.form input.2.1))
      out.1.decisions ∧
    ∃ d, out.2 = .decision (src.claim input.2.1 input.2.2) d

-- spec: logic.decide
def Denied (input : Mode × I × X) : Fault → Prop
  | .placement => input.1 = .runtime
  | .part e => input.1 = .logical ∧
      Rejects (src.resolve input.2.1) (requests (src.scope input.2.1) (src.form input.2.1)) e

-- spec: logic.decide logic.decide.decider
theorem same {P : Prop} (a b : Decision P) : a = b := by
  have eq := Bool.eq_iff_iff.mpr (a.correct.trans b.correct.symm)
  cases a; cases b; cases eq; rfl

-- spec: logic.decide logic.decide.decider
theorem lowered (input : Mode × I × X) (out : Program × Guard) :
    lower src input = .ok out ↔ Admissible src input out := by
  rcases input with ⟨mode,i,x⟩
  rcases out with ⟨plan,g⟩
  cases mode with
  | runtime => simp [lower,Admissible]
  | logical =>
    constructor
    · simp only [lower]
      split
      · intro bad; contradiction
      · rename_i p d h
        intro yes
        have valid := (generated ..).mp h
        cases yes
        exact ⟨rfl,valid.1,valid.2.1,_,rfl⟩
    · rintro ⟨_,source,steps,b,eq⟩
      have ok : compile (src.resolve i) (src.scope i) (src.form i) = .ok plan :=
        (compiled ..).mpr ⟨source,steps⟩
      simp only [lower]
      split
      · rename_i e bad
        have fault := (diagnostic ..).mpr ((DecisionFunction.failure ..).mp bad)
        rw [ok] at fault
        contradiction
      · rename_i p d yes
        have valid := (generated ..).mp yes
        have h := (compiled ..).mpr ⟨valid.1,valid.2.1⟩
        obtain rfl := Except.ok.inj (h.symm.trans ok)
        change g = _ at eq
        rw [eq]
        exact congrArg (fun bit => Except.ok (p,Guard.decision (src.claim i x) bit)) (same ..)

-- spec: logic.decide
theorem rejected (input : Mode × I × X) (e : Fault) :
    lower src input = .error e ↔ Denied src input e := by
  rcases input with ⟨mode,i,x⟩
  cases mode with
  | runtime => cases e <;> simp [lower,Denied]
  | logical =>
    cases e <;> simp only [lower,Denied,← DecisionFunction.failure]
    all_goals split <;> simp_all

-- spec: logic.decide
def stage : Stage (Mode × I × X) (Program × Guard) Fault :=
  ⟨Admissible src,Denied src,lower src,lowered src,rejected src⟩

-- spec: logic.decide logic.if logic.decide.facts
theorem condition (i : I) (x : X) (plan : Program) (g : Guard)
    (h : lower src (.logical,i,x) = .ok (plan,g)) (m : Interpretation) (b : Bool) :
    LogicalIf.splitIf (.boolean g) =
      .ok (LogicalIf.context g true,LogicalIf.context g false) ∧
    (LogicalIf.context g b).fact = some ⟨src.claim i x,b⟩ ∧
    (value m g = b ↔ (Fact.mk (src.claim i x) b).holds) := by
  obtain ⟨_,_,_,d,eq⟩ := (lowered ..).mp h
  change g = _ at eq
  rw [eq]
  exact ⟨rfl,rfl,both d.correct b⟩

end Reference.Validity.DecisionUse
