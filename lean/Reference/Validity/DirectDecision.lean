import Reference.Validity.StrategySimplify

/-! Concrete evidence for decisions from a direct Boolean fact or
from either signed branch equation. Other decision procedures can
also discharge the same Correct interface. -/
namespace Reference.Validity.DirectDecision
open StrategyGoal StrategyTerm StrategySimplify StrategyDecided BranchGoals

-- spec: logic.strategy.steps logic.if
def read (s : Site) (c : Source) (f : Fact) : Option Bool :=
  if f.proposition = c then some true
  else if f.proposition = sign s c true then some true
  else if f.proposition = sign s c false then some false else none

-- spec: logic.strategy.steps
def answers (s : Site) (fs : List Fact) : Answers :=
  fun c => fs.findSome? (read s c)

-- spec: logic.strategy.steps
theorem first (s : Site) (fs : List Fact) (c : Source) (out : Option Bool) :
    answers s fs c = out ↔ StrategyFind.First (read s c) fs out := by
  have yes : StrategyFind.First (read s c) fs (answers s fs c) := by
    induction fs with
    | nil => exact .empty
    | cons f fs ih =>
      cases eq : read s c f with
      | none => simpa [answers,eq] using (StrategyFind.First.skip eq ih)
      | some b => simpa [answers,eq] using (StrategyFind.First.found (xs := fs) eq)
  exact ⟨fun h => h ▸ yes,StrategyFind.unique _ _ _ _ yes⟩

-- spec: logic.strategy.steps logic.if
theorem correct {s : Site} (m : Model s)
    (boolean : ∀ c, s.isBool c = true → m.holds c → m.value c = true)
    (fs : List Fact) (facts : known m.toMeaning fs) : Correct m (answers s fs) := by
  intro c b typed h
  rw [first] at h
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    cases h with
    | skip _ more => exact ih (fun a mem => facts a (.tail _ mem)) more
    | found hit =>
      have yes := facts f (.head _)
      unfold read at hit
      split at hit
      · rename_i eq
        rw [eq] at yes
        exact (boolean c typed yes).trans (Option.some.inj hit)
      · split at hit
        · rename_i eq
          rw [eq] at yes
          exact ((m.signed _ _ (m.typed c typed)).mp yes).trans (Option.some.inj hit)
        · split at hit
          · rename_i eq
            rw [eq] at yes
            exact ((m.signed _ _ (m.typed c typed)).mp yes).trans (Option.some.inj hit)
          · contradiction

-- spec: logic.strategy.steps logic.if
theorem branch_answer (s : Site) (c : Source) (b : Bool) (typed : s.isBool c = true)
    (g : Goal) :
    decided s (answers s (branch s g c b).facts) c = some ⟨c,literal s b⟩ := by
  apply (given ..).mpr
  refine ⟨typed,b,(first ..).mpr (.found ?_),rfl⟩
  have distinct : sign s c b ≠ c := by unfold sign; intro h; cases h
  cases b <;> simp [read,distinct,Ne.symm (opposite s c)]

-- spec: logic.strategy.steps logic.if logic.decide.facts
theorem reflects {s : Site} (m : Model s) (c : Source) (typed : s.isBool c = true)
    (p : Prop) (d : DecisionFact.Decision p) (represents : m.value c = d.result)
    (facts : Answers) (ok : Correct m facts) (b : Bool) (answer : facts c = some b) :
    (DecisionFact.Fact.mk p b).holds :=
  (decision m c typed p d represents b).mp
    ((m.signed _ _ (m.typed c typed)).mpr (ok c b typed answer))

end Reference.Validity.DirectDecision
