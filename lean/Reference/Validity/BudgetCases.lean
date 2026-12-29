import Reference.Validity.SimplifyCases

/-! Boundary tests of the transition system. The counter is an
abstract lookup, not a claim about equality of numeric constants. -/
namespace Reference.Validity.BudgetCases
open StrategyTerm StrategyGoal StrategyOpen StrategySimplify
open SimplifyCases (snapshot proposal engine small short ltThree)
open StrategyCases (x y)

-- spec: logic.strategy.steps
def atKey (n : Nat) : Source := .leaf (.other n)

-- spec: logic.strategy.steps
def advance : Lookup
  | .leaf (.other n) => some ⟨atKey n,atKey (n+1)⟩
  | _ => none

-- spec: logic.strategy.steps
theorem limit (fuel n : Nat) :
    (RewriteBudget.run advance fuel (atKey n)).out = atKey (n+fuel) ∧
    (RewriteBudget.run advance fuel (atKey n)).trace.length = fuel := by
  induction fuel generalizing n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have move : StrategySwap.replace ⟨atKey n,atKey (n+1)⟩ (atKey n) = atKey (n+1) :=
      StrategySwap.hit ⟨atKey n,atKey (n+1)⟩
    have yes : StrategyFind.seek advance (atKey n) = some ⟨atKey n,atKey (n+1)⟩ := rfl
    rw [RewriteBudget.run,yes]
    dsimp only
    rw [move,List.length_cons,(ih (n+1)).1,(ih (n+1)).2,Nat.add_assoc,Nat.add_comm 1]
    exact ⟨rfl,rfl⟩

-- spec: logic.strategy.steps
theorem hundred (fs : List Fact) :
    simplify (fun _ => advance) ⟨atKey 0,fs⟩ = ⟨atKey 100,fs⟩ := by
  rw [simplify,(limit 100 0).1]

-- spec: logic.strategy.steps logic.strategy.goal
theorem twenty :
    let old : List Fact := [⟨1,atKey 0⟩,⟨0,atKey 2⟩]
    StrategyLearn.learn snapshot (fun _ => advance) 2 ⟨x,old⟩ =
      ⟨x,⟨2,atKey 20⟩ :: ⟨3,atKey 22⟩ :: old⟩ := rfl

-- spec: logic.strategy.steps logic.strategy.equation
def reflexive : Lookup := lookup StrategyEncoding.presentation (EquationCases.goal 1)
  (.lemma (.same (.slot 0) (.slot 0)) [])

-- spec: logic.strategy.steps logic.strategy.equation
theorem skip :
    simplify (engine [reflexive,small]) ⟨short x,[]⟩ = ⟨ltThree x,[]⟩ ∧
    simplify (engine [reflexive,small] ⟨true,false⟩) ⟨short x,[]⟩ = ⟨short x,[]⟩ :=
  ⟨rfl,rfl⟩

-- spec: logic.strategy.steps
def toggle : Lookup := fun t =>
  if t = x then some ⟨x,y⟩ else if t = y then some ⟨y,x⟩ else none

-- spec: logic.strategy.steps logic.strategy.goal
theorem cycle :
    let g : Goal := ⟨x,[⟨0,x⟩]⟩
    (RewriteBudget.run toggle 100 x).trace.length = 100 ∧
    StrategyLearn.learn snapshot (fun _ => toggle) 1 g = g ∧
    StrategyLearn.learn ⟨false,true,true⟩ (fun _ => toggle) 1 g =
      ⟨x,[⟨1,x⟩,⟨0,x⟩]⟩ := ⟨rfl,rfl,rfl⟩

end Reference.Validity.BudgetCases
