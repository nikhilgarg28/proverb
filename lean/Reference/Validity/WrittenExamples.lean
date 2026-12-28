import Reference.Validity.WrittenStrategy
import Reference.Validity.WrittenCases
import Reference.Validity.StrategyCases

/-! The names amendment acts only on the goal of a strategy. These
witnesses stop at the resulting proposition, before compute, linear
arithmetic or the final proof check. -/
namespace Reference.Validity.WrittenExamples
open NameCases (root child caller request path)
open NameGrant StrategyGoal StrategyTerm
open StrategyCases (x y call body)
open StrategyEncoding (presentation)
open NameExamples (env)
open WrittenStrategy (run)

-- spec: logic.unfold.scope logic.unfold.open
def one (n : Nat) (a : Source) : Source := .pair .call (.leaf (.name (.fn n))) a

-- spec: logic.unfold.scope logic.unfold.open
def given (n : Nat) (t : EquationPattern.Pattern 1) : Path :=
  ⟨n,n,true,.definition ⟨root,.free⟩ (some ⟨1,1,.direct,t⟩)⟩

-- spec: logic.unfold.scope logic.unfold.open
def first := given 1 (.slot 0)

-- spec: logic.unfold.scope logic.unfold.open
def second := given 2 (.app (.leaf (.name 1)) (.slot 0))

-- spec: logic.unfold.scope logic.unfold.open
def wantEq (n : Nat) (a : Source) : Goal := ⟨.pair .same (one n a) a,[]⟩

-- spec: logic.unfold.scope logic.unfold.open
def same (a : Source) : Goal := ⟨.pair .same a a,[]⟩

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.steps
theorem ordered :
    run caller presentation env (wantEq 2 x) (request [second,first]) = .ok (same x) ∧
    run caller presentation env (wantEq 2 x) (request [second]) = .ok (wantEq 1 x) ∧
    run caller presentation env (wantEq 2 x) (request [first,second]) = .ok (wantEq 1 x) :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.steps
theorem maximum :
    run caller presentation env ⟨call 4 x (call 8 x y),[]⟩ (request [path root]) =
      .ok ⟨call 4 x (body x y),[]⟩ := rfl

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names
theorem hidden (g : Goal) :
    run caller presentation env g (request [path child]) = .error (.unavailable 5) ∧
    run caller presentation env g (request [path ⟨1,[]⟩]) = .error (.unavailable 5) := ⟨rfl,rfl⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem selected :
    run caller presentation env (wantEq 1 x) (request [first]) = .ok (same x) ∧
    run caller presentation env (wantEq 1 x) (request []) = .ok (wantEq 1 x) ∧
    (wantEq 1 x).proposition ≠ (same x).proposition := ⟨rfl,rfl,by decide⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem unrelated :
    let zero := Tree.leaf (.number 0)
    let later := Goal.mk (wantEq 1 x).proposition [⟨4,(wantEq 1 zero).proposition⟩]
    run caller presentation env (wantEq 1 zero) (request [first]) = .ok (same zero) ∧
    run caller presentation env later (request []) = .ok later ∧
    (wantEq 1 zero).proposition ≠ later.proposition := ⟨rfl,rfl,by decide⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem escaped :
    let later := Goal.mk (wantEq 1 x).proposition [⟨4,(wantEq 1 x).proposition⟩]
    let other := Goal.mk later.proposition [⟨4,(same x).proposition⟩]
    run caller presentation env (wantEq 1 x) (request [first]) = .ok (same x) ∧
    run caller presentation env later (request []) = .ok later ∧
    run caller presentation env (same x) (request [first]) = .ok (same x) ∧
    run caller presentation env other (request []) = .ok other ∧
    (same x).proposition ≠ other.proposition := ⟨rfl,rfl,rfl,rfl,by decide⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem propositions :
    let le := Path.mk 7 7 true (.definition ⟨root,.free⟩
      (some ⟨2,2,.direct,EquationCases.binary 4 (.slot 0) (.slot 1)⟩))
    let eq := Path.mk 9 9 true (.definition ⟨root,.free⟩
      (some ⟨2,2,.direct,.app (.app (.leaf (.form 2)) (.slot 0)) (.slot 1)⟩))
    run caller presentation env ⟨call 7 x x,[]⟩ (request [le]) = .ok ⟨call 4 x x,[]⟩ ∧
    run caller presentation env ⟨call 9 x x,[]⟩ (request [eq]) = .ok (same x) := ⟨rfl,rfl⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem no_grant (facts : List Fact) (n : Int) :
    let sum := Goal.mk (.pair .same (call 3 (.leaf (.number 2)) (.leaf (.number 5)))
      (.leaf (.number n))) facts
    let variableGoal := Goal.mk x [⟨3,x⟩]
    run caller presentation env sum (request []) = .ok sum ∧
    run caller presentation env variableGoal (request []) = .ok variableGoal := ⟨rfl,rfl⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem let_value (e : EquationPattern.Expr) :
    WrittenConversion.elaborate SignatureCases.member .transparent .hole
      ⟨.body (.plain e),.body (.plain e)⟩ =
      .ok ⟨e,e,[],.reflexivity⟩ := by
  simp [WrittenConversion.elaborate,WrittenCheck.verify,WrittenCheck.read,
    WrittenEquality.term,SignatureTree.check,WrittenEquality.align,WrittenEquality.strip,Except.map]
  rfl

end Reference.Validity.WrittenExamples
