import Reference.Validity.ByArgument
import Reference.Validity.RunAttempts
import Reference.Validity.ForallCases

/-! Dispatch the typed closures in RFC 0101 on the observed goal.
The max example records the two new goals and checks their arithmetic
separately. A failed first attempt retains the precise failing goal. -/
namespace Reference.Validity.ByClosures
open StrategyGoal StrategyTerm StrategyCases StrategyOpen RunAttempts ByArgument
open RunCases (compiler perms)

-- spec: logic.prove.strategy
def strategy : StrategyRun.Code Lookup Leaves :=
  fun g names => .more (.builtin ⟨1,0⟩ none) (fun _ => split (openNames names g))

-- spec: logic.prove.strategy logic.strategy.run
theorem ordered :
    choose ⟨.prove,.closure true false,.logical [.goal] .optionProof strategy⟩ =
      .ok (.strategy strategy) ∧
    StrategyRun.execute (compiler 11) ⟨7,RunAttempts.want,[maximum],perms,[]⟩ strategy =
      .ok ⟨(side true,side false),⟨perms,[(⟨.std,2⟩,3)]⟩⟩ := ⟨rfl,in_order⟩

-- spec: logic.prove.strategy
def runtimeGoal (b : Bool) : Goal :=
  ⟨.pair .same (call 8 x y) (if b then y else x),
    [⟨1,BranchGoals.sign (SplitCases.site 1) (call 4 x y) b⟩]⟩

-- spec: logic.prove.strategy
def result (outer inner : Bool) : Goal :=
  ⟨.pair .same (if inner then y else x) (if outer then y else x),
    ⟨3,BranchGoals.sign (SplitCases.site 3) (call 4 x y) inner⟩ :: (runtimeGoal outer).facts⟩

-- spec: logic.prove.strategy logic.strategy.run
theorem runtime (b : Bool) :
    StrategyRun.execute (compiler 11) ⟨7,runtimeGoal b,[maximum],perms,[]⟩ strategy =
      .ok ⟨(result b true,result b false),⟨perms,[(⟨.std,2⟩,3)]⟩⟩ := by cases b <;> rfl

-- spec: logic.prove.strategy
theorem runtime_valid (a b : Nat) (outer inner : Bool)
    (first : outer = true ↔ a ≤ b) (second : inner = true ↔ a ≤ b) :
    (if inner then b else a) = if outer then b else a := by
  simp only [second,first]

-- spec: logic.prove.strategy
def falseClaim : Goal := ⟨call 4 (call 8 x y) x,[]⟩

-- spec: logic.prove.strategy
def fails : StrategyRun.Code Lookup Nat := fun g names =>
  .more (.builtin ⟨1,0⟩ none) fun _ =>
    .more (.call ⟨.std,2⟩) fun _ =>
      match BranchGoals.plan (SplitCases.site 3) (openNames names g) .auto with
      | none => .done none
      | some pair => RunCases.finish .linear pair.yes none

-- spec: logic.prove.strategy logic.strategy.run
theorem failed :
    let owed : Goal := ⟨call 4 y x,[⟨3,BranchGoals.sign (SplitCases.site 3) (call 4 x y) true⟩]⟩
    StrategyRun.execute (compiler 7) ⟨7,falseClaim,[maximum],perms,[]⟩ fails =
      .error (.atStrategy 7 (.noProof owed)) ∧ ¬ (∀ a b : Nat, a ≤ b → b ≤ a) :=
  ⟨rfl,fun h => Nat.not_succ_le_zero 0 (h 0 1 (by decide))⟩

-- spec: logic.prove.strategy
theorem about_goals (f : Proof) :
    let domain := Tree.leaf (Leaf.name (.type 31))
    let localRef := SpecializeCases.ref 1
    let concl := Tree.pair .same localRef localRef
    let all := Tree.pair (.bind (some 1)) domain concl
    choose (N := Nat) (P := Nat) ⟨.prove,.closure true false,.proof f⟩ = .ok (.proof f) ∧
    ForallIntro.prepare (SplitCases.site 7) ⟨⟨all,[]⟩,[]⟩ [⟨1,some (.data domain)⟩] =
      some ⟨⟨concl,[]⟩,[(1,domain)]⟩ ∧ (∀ g : Goal, g = g) := ⟨rfl,rfl,fun _ => rfl⟩

-- spec: logic.prove.strategy logic.strategy.run
theorem supplied_names (c : StrategyEvent.Compiler) (g : Goal) (bound : Lookup)
    (fits : Goal → List Lookup → StrategyDemand.Program Nat) :
    let site : StrategyRun.Site Lookup := ⟨7,g,[bound],perms,[]⟩
    choose ⟨.operation,.closure true true,.logical [.goal] .optionProof fits⟩ =
      .ok (.strategy fits) ∧
    StrategyRun.execute c site fits =
      StrategyRun.execute c site (fun _ _ => fits g [bound]) :=
  ⟨rfl,StrategyRun.independent _ _ _ _ rfl⟩

end Reference.Validity.ByClosures
