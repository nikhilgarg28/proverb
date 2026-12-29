import Reference.Validity.HoleArguments
import Reference.Validity.HoleValue
import Reference.Validity.ScopeNames

/-! Ordinary equality uses with the same fact representation as
proof-block exit. In particular, only the explicit substitution step
may replace an arbitrary equal variable in a proposition. -/
namespace Reference.Validity.HoleEqualityCases
open EquationValue EquationPattern
open EquationCases (x y)
open ProofExampleModel (call)
open StrategyCases (px)
open SignatureCases (member)

-- spec: logic.eq.use logic.hole.fact
def z := Expr.leaf (.localId 2)
-- spec: logic.eq.use logic.hole.fact
def w := Expr.leaf (.localId 3)

-- spec: logic.eq.use logic.hole.fact
theorem middle :
    HoleEquation.prove [same x y,same y z] x z = true ∧
    HoleEquation.prove [same x y,same z y] x z = true ∧
    HoleEquation.prove [same x y,same y z,same z w] x w = false ∧
    HoleEquation.prove [same x y] y x = true ∧
    HoleEquation.prove [] y x = false := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.eq.use logic.hole.goal
theorem argument_goals (f : Expr) :
    let rows : List HoleArguments.Row := [⟨0,[],x,y⟩,⟨1,[],z,w⟩,⟨2,[],w,w⟩]
    HoleArguments.offer ⟨false,f,f,rows⟩ = some [same x y,same z w] ∧
    HoleArguments.offer ⟨true,f,f,rows⟩ = none ∧
    HoleArguments.offer ⟨false,f,f,[⟨0,[],x,y⟩,⟨1,[0],z,w⟩]⟩ = none ∧
    HoleArguments.offer ⟨false,f,f,[⟨0,[],x,x⟩,⟨1,[0],z,w⟩]⟩ = some [same z w] := by
  simp only [HoleArguments.offer,ne_eq,not_true_eq_false,decide_false,Bool.or_false]
  exact ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.eq.use logic.hole.goal
theorem changed_head :
    HoleArguments.offer ⟨false,x,y,[⟨0,[],x,x⟩]⟩ = none := rfl

-- spec: logic.eq.use logic.hole.goal
def replace (v : Expr) : HoleValue.Request :=
  ⟨fun _ => false,0,v,call 7 x,[same x v,call 7 x]⟩

-- spec: logic.eq.use logic.hole.goal
theorem known :
    let num := Expr.leaf (.number 3)
    let someY := Expr.app (.leaf (.ctor 1)) y
    HoleValue.alternate (replace num) = some (call 7 num,[same num num,call 7 num]) ∧
    HoleValue.alternate (replace someY) = some (call 7 someY,[same someY someY,call 7 someY]) ∧
    HoleValue.alternate (replace y) = none ∧
    HoleValue.alternate (replace (call 8 y)) = none ∧
    HoleValue.alternate {replace num with facts := []} = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.eq.use logic.eq.replace
theorem by_hand :
    let pred : Pattern 1 := .app (.leaf (.name 7)) (.slot 0)
    invoke (.subst x y pred) [same x y,call 7 x] = .ok (call 7 y) ∧
    invoke (.subst x y pred) [same x y,call 7 y] = .error () ∧
    invoke (.sym y x) [same y x] = .ok (same x y) ∧
    invoke (.sym y x) [EquationCases.call 5 y x] = .error () := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.eq.use logic.eq.replace logic.unfold.scope
theorem one_proof :
    let a := StrategyCases.x
    let b := StrategyCases.y
    let h := StrategyGoal.Fact.mk 0 (.pair .same a b)
    let k := StrategyGoal.Fact.mk 1 (px b)
    let goal := StrategyGoal.Goal.mk (px a) [h,k]
    let goal2 := call 13 (EquationCases.call 2 x (.leaf (.number 1)))
    let later := [call 13 x,call 13 (EquationCases.call 2 y (.leaf (.number 1))),call 13 y,same x y]
    StrategyFacts.substitute goal = ⟨px b,[h,k]⟩ ∧
    ScopeSearch.prepare ⟨member,later⟩ .hole (.body (.plain goal2)) =
      .ok ⟨goal2,later⟩ := ⟨rfl,rfl⟩

end Reference.Validity.HoleEqualityCases
