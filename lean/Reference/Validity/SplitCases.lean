import Reference.Validity.StrategyParts
import Reference.Validity.StrategyCases

/-! Representative proof descriptions record their leaf goals so a
successful result checks every proposition, fact and captured local.
The leaves are obligations for later linear arithmetic or check. -/
namespace Reference.Validity.SplitCases
open StrategyTerm StrategyGoal StrategyParts BranchGoals
open BranchReduce
open StrategyCases (x y z call body maximum)

-- spec: logic.strategy.steps
def site (id : Nat) : Site :=
  ⟨fun
    | .leaf (.ref 0) => true
    | .pair .call (.pair .call (.leaf (.name (.fn 4))) _) _ => true
    | _ => false,
   fun b => if b then 20 else 21,by decide,id⟩

-- spec: logic.strategy.steps
def leaf : Try Frame := some

-- spec: logic.strategy.steps
def test := call 4 x y

-- spec: logic.strategy.steps
def plusOne (a : Source) := call 14 a (.leaf (.number 1))

-- spec: logic.strategy.steps
def moved (facts : List Fact) : Frame :=
  ⟨⟨.pair .same (.fork .ifThen x (plusOne y) (plusOne z))
      (plusOne (.fork .ifThen x y z)),facts⟩,[]⟩

-- spec: logic.strategy.steps
def side (a : Source) (b : Bool) (facts : List Fact) : Frame :=
  ⟨⟨.pair .same (plusOne a) (plusOne a),⟨3,sign (site 3) x b⟩ :: facts⟩,[]⟩

-- spec: logic.strategy.steps
theorem moved_out (facts : List Fact) :
    run (site 3) (moved facts) (.byCases (.explicit x) leaf leaf) =
      some (.branches x (side y true facts) (side z false facts)) := rfl

-- spec: logic.strategy.steps
theorem nested_test :
    takeSide x true (.fork .ifThen x (.fork .ifThen x y z) x) = y ∧
    takeSide x false (.fork .ifThen x x (.fork .ifThen x y z)) = z ∧
    takeSide x false (.fork .matchList x y z) = .fork .matchList x y z := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.steps
def firstOfThree : Frame :=
  ⟨StrategyOpen.openNames [maximum,maximum]
    ⟨call 4 x (call 8 (call 8 x y) z),[]⟩,[]⟩

-- spec: logic.strategy.steps
def two (f : Frame) : Option (Proof Frame) := run (site 4) f (.byCases .auto leaf leaf)

-- spec: logic.strategy.steps
def endGoal (a : Source) (b side : Bool) : Frame :=
  ⟨⟨call 4 x (if side then z else a),
    [⟨4,sign (site 4) (call 4 a z) side⟩,⟨3,sign (site 3) test b⟩]⟩,[]⟩

-- spec: logic.strategy.steps
def second (a : Source) (b : Bool) : Proof Frame :=
  .branches (call 4 a z) (endGoal a b true) (endGoal a b false)

-- spec: logic.strategy.steps
theorem inside :
    firstOfThree.goal.proposition = call 4 x (body (body x y) z) ∧
    SplitOrder.pick firstOfThree.goal.proposition = some test ∧
    run (site 3) firstOfThree (.byCases .auto two two) =
      some (.branches test (second y true) (second x false)) := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.steps
theorem no_if (facts : List Fact) :
    run (site 3) ⟨⟨call 4 x (.leaf (.number 3)),facts⟩,[]⟩ (.byCases .auto leaf leaf) =
      none := rfl

-- spec: logic.strategy.steps
theorem required :
    run (site 3) (moved []) (.byCases (.explicit y) leaf leaf) = none ∧
    run (site 3) (moved []) (.byCases .auto leaf (fun _ => none)) = none ∧
    run (site 3) (moved []) (.byCases .auto (fun _ => none) leaf) = none ∧
    run (site 3) (moved []) (.both leaf leaf) = none ∧
    run (site 3) (moved []) (.intro leaf) = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.SplitCases
