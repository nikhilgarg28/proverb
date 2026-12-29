import Reference.Validity.ScopeLinear
import Reference.Validity.ProofExampleModel
import Reference.Validity.StrategyCases

/-! Scope witnesses after ordinary binding and type checking. A call
to next stands for adding one, wrapper calls next. The second example
uses a proposition and the identity predicate in subst. -/
namespace Reference.Validity.ScopeCases
open EquationPattern EquationValue ProofBlock ProofUse ScopeSearch
open SignatureCases (member)
open SignatureExamples (unary)
open ProofExampleModel (call)
open EquationCases (x y binary)
open WrittenEquality (Pair)

-- spec: logic.unfold.scope
def formula (n : Nat) (body : Pattern 1) : Term :=
  .equation ⟨.body (.plain (call n x)),.body (unary n body)⟩

-- spec: logic.unfold.scope
def inc := call 3 x

-- spec: logic.unfold.scope
def plusOne := EquationCases.call 2 x (.leaf (.number 1))

-- spec: logic.unfold.scope
def successor := formula 3 (binary 2 (.slot 0) (.leaf (.number 1)))

-- spec: logic.unfold.scope
def wrapper := formula 4 (.app (.leaf (.name 3)) (.slot 0))

-- spec: logic.unfold.scope
def initial : State := ⟨member,[]⟩

-- spec: logic.unfold.scope
def boundary (q : Expr) : ProofBoundary.Boundary :=
  ⟨fun i => decide (i = 0),member.policy,[.everywhere],q⟩

-- spec: logic.unfold.scope
theorem by_hole :
    run member .transparent [] successor = .ok (same inc plusOne) ∧
    run member .transparent [] (.equation ⟨.body (.plain inc),.body (.plain plusOne)⟩) =
      .error () := ⟨rfl,rfl⟩

-- spec: logic.unfold.scope logic.eq.use logic.hole.linear
theorem arithmetic :
    let s := State.mk member [same inc plusOne]
    let goal := EquationCases.call 9 x inc
    retain .transparent successor initial = .ok s ∧
    prepare s .linear (.body (.plain goal)) = .ok ⟨goal,[same inc plusOne]⟩ ∧
    prepare s .compute (.body (.plain inc)) = .ok ⟨inc,[]⟩ ∧
    ∀ v : Expr → Int, v inc = v x + 1 → v x < v inc :=
  ⟨rfl,rfl,rfl,fun v h => ScopeLinear.successor v inc x h⟩

-- spec: logic.unfold.scope logic.eq.use
theorem returned :
    retain .sealed (.exit (boundary (same inc plusOne)) (.bind successor (.take 0))) initial =
      .ok ⟨member,[same inc plusOne]⟩ ∧
    run member .transparent [] (.exit (boundary (same inc plusOne)) successor) =
      .ok (same inc plusOne) := ⟨rfl,rfl⟩

-- spec: logic.unfold.scope logic.eq.use
theorem reversed :
    run member .sealed [] (.bind successor (.call (.sym inc plusOne) [0])) =
      .ok (same plusOne inc) := rfl

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
theorem composition :
    let compose := Term.call (.trans (call 4 x) inc plusOne)
    run member .sealed [] (.bind wrapper (.bind successor (compose [1,0]))) =
      .ok (same (call 4 x) plusOne) ∧
    run member .sealed [] (.bind wrapper (.bind successor (compose [0,1]))) =
      .error () := ⟨rfl,rfl⟩

-- spec: logic.unfold.scope logic.eq.use
theorem congruence :
    let fn : Pattern 1 := .app (.leaf (.name 6)) (.slot 0)
    run member .sealed [] (.bind successor (.call (.congr inc plusOne fn) [0])) =
      .ok (same (call 6 inc) (call 6 plusOne)) := rfl

-- spec: logic.unfold.scope
def p := call 8 x

-- spec: logic.unfold.scope
def relation := formula 8 (.app (.app (.leaf (.form 2)) (.slot 0)) (.slot 0))

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
theorem substitution :
    let flip := Term.call (.sym p (same x x)) [0]
    let useProof := Term.call (.subst (same x x) p (.slot 0)) [0,2]
    run member .transparent [same x x] (.bind relation (.bind flip useProof)) = .ok p ∧
    run member .transparent [] (.bind relation (.take 0)) = .ok (same p (same x x)) ∧
    run member .transparent [] (.bind relation (.exit (boundary p) (.take 0))) =
      .error () := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
theorem explicit_only :
    let a := StrategyCases.x
    let pred := StrategyTerm.Tree.pair .call (.leaf (.name (.fn 8))) a
    let fact := StrategyGoal.Fact.mk 1 (.pair .same pred (.pair .same a a))
    StrategyEncoding.encode fact.proposition = same p (same x x) ∧
    StrategyFacts.substitute ⟨pred,[fact]⟩ = ⟨.pair .same a a,[fact]⟩ ∧
    prepare ⟨member,[same p (same x x)]⟩ .hole (.body (.plain p)) =
      .ok ⟨p,[same p (same x x)]⟩ := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.scope
theorem captures :
    let old := State.mk member [p]
    prepare old .hole (.body (.plain (call 8 y))) = .ok ⟨call 8 y,[p]⟩ ∧
    run member .transparent [p] (.exit (boundary (call 8 y)) (.take 0)) = .error () ∧
    run member .sealed [call 8 y] (.exit (boundary (call 8 y)) (.take 0)) = .error () ∧
    run member .sealed [p] (.exit (boundary p) (.take 0)) = .ok p := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.scope
theorem private_binding :
    let result := same inc plusOne
    let inner := Term.bind relation (.bind successor (.take 0))
    let saved := State.mk member [result]
    retain .transparent (.exit (boundary result) inner) initial = .ok saved ∧
    run saved.frame .transparent saved.facts (.take 1) = .error () ∧
    run saved.frame .transparent saved.facts (.take 0) = .ok result := ⟨rfl,rfl,rfl⟩

end Reference.Validity.ScopeCases
