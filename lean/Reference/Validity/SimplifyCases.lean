import Reference.Validity.LearnSound
import Reference.Validity.DirectDecision
import Reference.Validity.SplitCases

/-! Resolved portions of decided-by-a-fact, simplify-a-fact and
step-that-does-not-apply. The competing branch and fold lemma use
the same input syntax and the actual equation matcher. -/
namespace Reference.Validity.SimplifyCases
open StrategyGoal StrategyTerm StrategySimplify StrategyOpen StrategyDecided
open StrategyCases (x y z call maximum)
open StrategyEncoding (presentation)

-- spec: logic.strategy.steps
def site := SplitCases.site 5
-- spec: logic.strategy.steps
def facts : List Fact := [⟨4,x⟩]
-- spec: logic.strategy.steps
def test : Source := .fork .ifThen x y z
-- spec: logic.strategy.steps
def proposal : SimplifyChoice.Policy := ⟨true,true⟩
-- spec: logic.strategy.steps
def snapshot : StrategyLearn.Policy := ⟨false,true,false⟩
-- spec: logic.strategy.steps
def engine (names : List Lookup) (p := proposal) : Engine :=
  resolve p site (DirectDecision.answers site) (fun _ => names)

-- spec: logic.strategy.steps logic.eq.replace logic.if
theorem decided_swap :
    decided site (DirectDecision.answers site facts) x = some ⟨x,literal site true⟩ ∧
    StrategySwap.swap ⟨x,literal site true⟩ ⟨.pair .same test y,facts⟩ =
      ⟨.pair .same (.fork .ifThen (literal site true) y z) y,facts⟩ ∧
    decided site (DirectDecision.answers site []) x = none := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.steps logic.if
theorem sides :
    simplify (engine []) ⟨test,facts⟩ = ⟨y,facts⟩ ∧
    simplify (engine []) ⟨test,[⟨3,BranchGoals.sign site x false⟩]⟩ =
      ⟨z,[⟨3,BranchGoals.sign site x false⟩]⟩ ∧
    simplify (engine []) ⟨test,[]⟩ = ⟨test,[]⟩ := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.steps logic.strategy.equation
def foldPick : Lookup := lookup presentation (EquationCases.goal 3)
  (.lemma (.same
    (.app (.app (.app (.leaf (.form 1)) (.slot 0)) (.slot 1)) (.slot 2))
    (.app (.app (.app (.leaf (.name 23)) (.slot 0)) (.slot 1)) (.slot 2))) [])

-- spec: logic.strategy.steps
def opaqueCall : Source := .pair .call (call 23 x y) z

-- spec: logic.strategy.steps logic.strategy.equation logic.if
theorem competing :
    foldPick test = some ⟨test,opaqueCall⟩ ∧
    simplify (engine [foldPick]) ⟨test,facts⟩ = ⟨y,facts⟩ ∧
    simplify (engine [foldPick] ⟨false,true⟩) ⟨test,facts⟩ = ⟨opaqueCall,facts⟩ ∧
    y ≠ opaqueCall := ⟨rfl,rfl,rfl,by intro h; cases h⟩

-- spec: logic.strategy.steps logic.strategy.equation
def small : Lookup := lookup presentation (EquationCases.goal 1)
  (.definition 42 .direct (EquationCases.binary 15 (.slot 0) (.leaf (.number 3))))

-- spec: logic.strategy.steps
def short (a : Source) : Source := .pair .call (.leaf (.name (.fn 42))) a
-- spec: logic.strategy.steps
def ltThree (a : Source) := call 15 a (.leaf (.number 3))
-- spec: logic.strategy.steps
def weaker := call 4 x (.leaf (.number 3))

-- spec: logic.strategy.steps logic.strategy.equation logic.eq.replace logic.strategy.goal
theorem learned :
    StrategyLearn.learn snapshot (engine [small]) 2 ⟨weaker,[⟨1,short x⟩]⟩ =
      ⟨weaker,[⟨2,ltThree x⟩,⟨1,short x⟩]⟩ := rfl

-- spec: logic.strategy.steps
theorem arithmetic (a : Nat) (h : a < 3) : a ≤ 3 := Nat.le_of_lt h

-- spec: logic.strategy.steps logic.strategy.equation logic.eq.replace
theorem unchanged :
    let g : Goal := ⟨weaker,[⟨1,ltThree x⟩]⟩
    StrategyFacts.substitute (simplify (engine [maximum]) (openNames [maximum] g)) = g ∧
    StrategyLearn.learn snapshot (engine [maximum]) 2 g = g := ⟨rfl,rfl⟩

-- spec: logic.strategy.steps logic.eq.replace logic.strategy.equation
theorem copies :
    RewriteBudget.run (engine [small] proposal []) 100 (.pair .both (short x) (short x)) =
      ⟨.pair .both (ltThree x) (ltThree x),[⟨short x,ltThree x⟩]⟩ := rfl

-- spec: logic.strategy.steps logic.strategy.goal
theorem order :
    let old : List Fact := [⟨1,short x⟩,⟨0,short y⟩]
    StrategyLearn.learn snapshot (engine [small]) 2 ⟨weaker,old⟩ =
      ⟨weaker,⟨2,ltThree x⟩ :: ⟨3,ltThree y⟩ :: old⟩ ∧
    StrategyLearn.learn ⟨false,false,false⟩ (engine [small]) 2 ⟨weaker,old⟩ =
      ⟨weaker,⟨3,ltThree y⟩ :: ⟨2,ltThree x⟩ :: old⟩ := ⟨rfl,rfl⟩

-- spec: logic.strategy.steps logic.strategy.equation
def unwrap : Lookup := lookup presentation (EquationCases.goal 1) (.definition 43 .direct (.slot 0))

-- spec: logic.strategy.steps logic.strategy.goal logic.if
theorem visibility :
    let old : List Fact := [⟨1,.pair .call (.leaf (.name (.fn 43))) x⟩,⟨0,test⟩]
    StrategyLearn.learn snapshot (engine [unwrap]) 2 ⟨weaker,old⟩ = ⟨weaker,⟨2,x⟩ :: old⟩ ∧
    StrategyLearn.learn ⟨true,true,false⟩ (engine [unwrap]) 2 ⟨weaker,old⟩ =
      ⟨weaker,⟨2,x⟩ :: ⟨3,y⟩ :: old⟩ := ⟨rfl,rfl⟩

end Reference.Validity.SimplifyCases
