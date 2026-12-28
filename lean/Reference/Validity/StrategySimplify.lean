import Reference.Validity.RewriteBudget

/-! An engine takes the facts in scope to the available equations.
This includes the ordinary named matcher with its premise checks and
the Boolean decisions supplied in that context. -/
namespace Reference.Validity.StrategySimplify
open StrategyTerm StrategyGoal StrategySwap StrategyOpen

-- spec: logic.strategy.steps
abbrev Engine := List Fact → Lookup

-- spec: logic.strategy.steps
def known (m : Meaning) (fs : List Fact) := ∀ f ∈ fs, m.holds f.proposition

-- spec: logic.strategy.steps
def entails (m : Meaning) (g : Goal) := known m g.facts → m.holds g.proposition

-- spec: logic.strategy.steps logic.eq.replace
def Sound (m : Meaning) (engine : Engine) :=
  ∀ fs, known m fs → Lawful m (engine fs)

-- spec: logic.strategy.steps
def resolve (p : SimplifyChoice.Policy) (s : BranchGoals.Site)
    (answers : List Fact → StrategyDecided.Answers) (names : List Fact → List Lookup) :
    Engine := fun fs => SimplifyChoice.choose p s (answers fs) (names fs)

-- spec: logic.strategy.steps logic.eq.replace logic.if
theorem certified (p : SimplifyChoice.Policy) {s : BranchGoals.Site} (m : BranchGoals.Model s)
    (answers : List Fact → StrategyDecided.Answers) (names : List Fact → List Lookup)
    (ok : ∀ fs, known m.toMeaning fs → StrategyDecided.Correct m (answers fs))
    (valid : ∀ fs, known m.toMeaning fs → ∀ f ∈ names fs, Lawful m.toMeaning f) :
    Sound m.toMeaning (resolve p s answers names) :=
  fun fs h => SimplifyChoice.lawful p m _ (ok fs h) _ (valid fs h)

-- spec: logic.strategy.steps logic.eq.replace
def simplify (engine : Engine) (g : Goal) : Goal :=
  ⟨(RewriteBudget.run (engine g.facts) 100 g.proposition).out,g.facts⟩

-- spec: logic.strategy.steps logic.eq.replace
def Valid (engine : Engine) (g out : Goal) :=
  (∃ es, RewriteBudget.Valid (engine g.facts) 100 g.proposition ⟨out.proposition,es⟩) ∧
  out.facts = g.facts

-- spec: logic.strategy.steps logic.eq.replace
theorem simplified (engine : Engine) (g out : Goal) : simplify engine g = out ↔ Valid engine g out := by
  cases out
  simp only [simplify,Valid,← RewriteBudget.exact_run,Goal.mk.injEq]
  cases RewriteBudget.run (engine g.facts) 100 g.proposition
  simp [eq_comm]

-- spec: logic.strategy.steps logic.eq.replace
def stage (engine : Engine) : Stage Goal Goal Empty :=
  ⟨Valid engine,fun _ _ => False,fun g => .ok (simplify engine g),
    fun g out => by simp only [Except.ok.injEq,simplified],fun _ err => nomatch err⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem sound (m : Meaning) (engine : Engine) (law : Sound m engine) (g out : Goal)
    (valid : Valid engine g out) : entails m g ↔ entails m out := by
  obtain ⟨⟨es,path,_⟩,same⟩ := valid
  unfold entails
  rw [same]
  exact ⟨fun before h => (RewriteBudget.truth m _ (law _ h) _ _ es path).mp (before h),
    fun after h => (RewriteBudget.truth m _ (law _ h) _ _ es path).mpr (after h)⟩

-- spec: logic.strategy.steps
theorem unchanged (engine : Engine) (g : Goal)
    (no : ∀ t ∈ StrategyFind.order g.proposition, engine g.facts t = none) : simplify engine g = g := by
  unfold simplify
  rw [(RewriteBudget.idle _ 99 _).mpr no]

end Reference.Validity.StrategySimplify
