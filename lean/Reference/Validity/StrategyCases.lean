import Reference.Validity.StrategyEncoding
import Reference.Validity.StrategyFacts
import Reference.Validity.EquationCases
import Reference.Validity.TermArms

/-! Resolved calls and facts for opening, substitution and fact steps.
Each named equation below uses the ordinary equation matcher. -/
namespace Reference.Validity.StrategyCases
open StrategyTerm StrategyGoal StrategyFind StrategyOpen StrategyEncoding StrategySwap

-- spec: logic.strategy.steps
def x : Source := .leaf (.ref 0)
-- spec: logic.strategy.steps
def y : Source := .leaf (.ref 1)
-- spec: logic.strategy.steps
def z : Source := .leaf (.ref 2)
-- spec: logic.strategy.steps
def call (f : Nat) (a b : Source) : Source := .pair .call (.pair .call (.leaf (.name (.fn f))) a) b

-- spec: logic.strategy.steps logic.strategy.equation
def maximum := lookup presentation (EquationCases.goal 2) EquationCases.maximum

-- spec: logic.strategy.steps logic.strategy.equation
def body (a b : Source) := Tree.fork .ifThen (call 4 a b) b a

-- spec: logic.strategy.steps logic.strategy.equation
theorem max_iff (a b : Source) :
    maximum (call 8 a b) = some ⟨call 8 a b,body a b⟩ := by
  let args : EquationPattern.Args 2 := fun i => if i = 0 then encode a else encode b
  apply (offered ..).mpr
  exact ⟨⟨encode (call 8 a b),encode (body a b)⟩,⟨args,rfl,rfl,trivial,rfl⟩,body a b,rfl,rfl⟩

-- spec: logic.strategy.steps logic.eq.replace logic.strategy.equation
theorem steps (facts : List Fact) :
    openNames [maximum] ⟨call 4 x (call 8 x y),facts⟩ = ⟨call 4 x (body x y),facts⟩ := rfl

-- spec: logic.strategy.steps
theorem one_equation :
    seek maximum (call 4 x (call 8 x y)) = some ⟨call 8 x y,body x y⟩ := rfl

-- spec: logic.strategy.steps
theorem priority :
    seek maximum (.pair .same (call 8 (call 8 x y) z) (call 8 y z)) =
      some ⟨call 8 (call 8 x y) z,body (call 8 x y) z⟩ ∧
    seek maximum (.fork .ifThen (call 8 x y) (call 8 x z) (call 8 y z)) =
      some ⟨call 8 x y,body x y⟩ := ⟨rfl,rfl⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem duplicates :
    applyName maximum (.pair .same (call 8 x y) (call 8 x y)) =
      .pair .same (body x y) (body x y) ∧
    applyName maximum (.pair .same (call 8 x y) (call 8 y x)) =
      .pair .same (body x y) (call 8 y x) ∧
    replace ⟨x,.pair .call x y⟩ (.pair .same x x) =
      .pair .same (.pair .call x y) (.pair .call x y) := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem no_step (facts : List Fact) :
    openNames [maximum] ⟨call 4 x (.leaf (.number 3)),facts⟩ =
      ⟨call 4 x (.leaf (.number 3)),facts⟩ ∧
    openNames [] ⟨call 8 x y,facts⟩ = ⟨call 8 x y,facts⟩ := ⟨rfl,rfl⟩

-- spec: logic.strategy.steps
def rename (f k : Nat) : Lookup := lookup presentation (EquationCases.goal 2)
  (.definition f .direct (EquationCases.binary k (.slot 0) (.slot 1)))

-- spec: logic.strategy.steps logic.eq.replace
theorem ordered_names :
    run (call 12 x y) [rename 12 8,maximum] = body x y ∧
    run (call 12 x y) [maximum,rename 12 8] = call 8 x y := ⟨rfl,rfl⟩

-- spec: logic.strategy.steps
def px (a : Source) : Source := .pair .call (.leaf (.name (.fn 13))) a
-- spec: logic.strategy.steps
def xy : Fact := ⟨1,.pair .same x y⟩
-- spec: logic.strategy.steps
def yz : Fact := ⟨2,.pair .same y z⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem newest_first :
    StrategyFacts.substitute ⟨px x,[xy,yz]⟩ = ⟨px z,[xy,yz]⟩ ∧
    StrategyFacts.substitute ⟨px x,[yz,xy]⟩ = ⟨px y,[yz,xy]⟩ ∧
    StrategyFacts.substitute ⟨px y,[xy]⟩ = ⟨px y,[xy]⟩ := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.steps logic.eq.replace logic.strategy.goal
theorem rewritten_fact (older : List Fact) :
    let f : Fact := ⟨0,px x⟩
    let g := present ⟨px y,older ++ [f,xy]⟩
    let changed := StrategyFacts.withEq 3 ⟨x,y⟩ f
    g.facts = xy :: f :: older.reverse ∧
    StrategyFacts.equation xy = some ⟨x,y⟩ ∧ StrategyFacts.equation f = none ∧
    StrategyFacts.add g changed = ⟨px y,⟨3,px y⟩ :: xy :: f :: older.reverse⟩ := by
  simp only [present,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append]
  exact ⟨trivial,rfl,rfl,rfl⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem implication_pair :
    let prop := Tree.pair .both (.pair (.bind none) x y) (.pair (.bind none) y x)
    StrategyFacts.equation ⟨4,prop⟩ = none ∧
    StrategyFacts.substitute ⟨px x,[⟨4,prop⟩]⟩ = ⟨px x,[⟨4,prop⟩]⟩ := ⟨rfl,rfl⟩

-- spec: logic.strategy.steps logic.strategy.equation logic.strategy.term
theorem list_body :
    let nil := Tree.leaf (B := Option Nat) (Leaf.name (.constructor 0))
    let cons := Tree.leaf (B := Option Nat) (Leaf.name (.constructor 1))
    let opened := Tree.fork .matchList nil x
      (.pair .call (.pair .call cons (.leaf (.ref 2))) (call 7 (.leaf (.ref 3)) x))
    let fs := [lookup presentation (EquationCases.goal 2) (EquationCases.append 7)]
    run (call 7 nil x) fs = opened ∧ TermArms.view (describe [] opened) = none ∧
      run (call 7 x nil) fs = call 7 x nil := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.steps logic.strategy.equation
theorem partial_operator :
    readBack (.app (.leaf (.form 1)) (encode x)) = none ∧
    readBack (.app (.leaf (.name 8)) (encode x)) =
      some (.pair .call (.leaf (.name (.fn 8))) x) := ⟨rfl,rfl⟩

end Reference.Validity.StrategyCases
