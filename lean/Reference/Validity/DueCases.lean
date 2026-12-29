import Reference.Validity.DueUse
import Reference.Validity.StoreCases

/-! Decided obligations for prove!(_) in RFC 0101. The expected
proposition is supplied by the enclosing expression. Each arithmetic
example has a closed check on the resolved proposition and fact,
and an independent proof of its implication for arbitrary values. -/
namespace Reference.Validity.DueCases
open ProofDue DueUse StrategyGoal StrategyStore StrategyTerm
open StrategyCases (x call)
open RunCases (compiler due perms)
open StoreCases (build linear smaller proof)
open SimplifyCases (ltThree weaker)

-- spec: logic.prove.due
def context (place : Place) : Context Nat Nat :=
  ⟨7,[],perms,[],compiler 4,build,place⟩

-- spec: logic.prove.due
def use (c : Context Nat Nat) (g : Goal) (a : Argument Nat Nat) :=
  (inferred c .slot).check ⟨.proof g.proposition,g.facts.reverse,.written a⟩

-- spec: logic.prove.due logic.prove.strategy logic.strategy.goal
theorem assigned (c : Context Nat Nat) (g : Goal) (a : Argument Nat Nat) :
    use c g a = (applyAt c ⟨g,a⟩).mapError Sum.inr := by
  cases g
  simp only [use,equivalent,explicit,present,List.reverse_reverse]

-- The result type, written let annotation and expected argument type
-- all supply the very same expectation for this fixture.
-- spec: logic.prove.due logic.prove.strategy
theorem positions (priority : Priority) :
    (inferred (context .body) priority).check
      ⟨.proof weaker,due.facts.reverse,.written (.strategy (linear 8))⟩ =
        .ok ⟨.body,proof 8⟩ := rfl

-- spec: logic.prove.due logic.prove.strategy
def fact : Context Nat Nat :=
  {context .body with builder := {build with check := fun g t =>
    match g,t with
    | ⟨p,[⟨1,h⟩]⟩,.ordinary 1 => decide (p = h)
    | _,_ => false}}

-- spec: logic.prove.due logic.prove.strategy
theorem alternatives :
    use (context .body) due (.strategy (linear 8)) = .ok ⟨.body,proof 8⟩ ∧
    use fact ⟨ltThree x,due.facts⟩ (.proof (fun _ => some (.ordinary 1))) =
      .ok ⟨.body,.ordinary 1⟩ ∧
    use fact due (.proof (fun _ => some (.ordinary 1))) = .error (.inr (.invalid 7)) :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.prove.due logic.prove.strategy logic.strategy.erase
theorem signature :
    use (context .signature) smaller (.strategy (linear 9)) = .ok ⟨.signature,proof 9⟩ ∧
    applyAt (context .signature) (explicit smaller.proposition smaller.facts.reverse
      (.strategy (linear 9))) = .ok ⟨.signature,proof 9⟩ := ⟨rfl,rfl⟩

-- spec: logic.prove.due
def increment : Goal :=
  ⟨call 15 (SplitCases.plusOne x) (.leaf (.number (2^32))),
    [⟨1,call 15 x (.leaf (.number 10))⟩]⟩

-- spec: logic.prove.due
def operation : Context Nat Nat :=
  {context .body with builder := {build with check := fun g t =>
    match g,t with
    | ⟨p,[⟨1,h⟩]⟩,.join (.ordinary 10) (.ordinary 1) =>
      decide (p = increment.proposition ∧ h = call 15 x (.leaf (.number 10)))
    | _,_ => false}}

-- spec: logic.prove.due logic.prove.strategy
theorem nested :
    use operation increment (.strategy (linear 10)) = .ok ⟨.body,proof 10⟩ ∧
    use operation increment (.proof fun g =>
      match use operation g (.strategy (linear 10)) with
      | .ok entry => some entry.term
      | .error _ => none) = .ok ⟨.body,proof 10⟩ := ⟨rfl,rfl⟩

-- spec: logic.prove.due
theorem leaves (a i len : Nat) :
    (a < 3 → a ≤ 3) ∧ (i+1 < len → i < len) ∧ (a < 10 → a+1 < 2^32) :=
  ⟨(StoreCases.leaves a i len).1,(StoreCases.leaves a i len).2,
    fun h => Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (by decide)⟩

-- spec: logic.prove.due
theorem nothing (policy : Priority) (a : Argument Nat Nat) :
    (inferred (context .body) policy).check ⟨.absent,due.facts,.written a⟩ =
      .error (.inl .noProofDue) ∧
    (inferred (context .body) policy).check ⟨.other,due.facts,.written a⟩ =
      .error (.inl .noProofDue) := ⟨rfl,rfl⟩

-- spec: logic.prove.due
theorem redundant (policy : Priority) (p : Source) (facts : List Fact) :
    (inferred (context .body) policy).check ⟨.proof p,facts,.omitted⟩ =
      .error (.inl .writeHole) ∧
    (inferred (context .body) policy).check ⟨.proof p,facts,.blank⟩ =
      .error (.inl .writeHole) := ⟨rfl,rfl⟩

-- spec: logic.prove.due logic.prove.strategy
theorem invalid :
    use (context .body) due (.strategy (linear 0)) = .error (.inr (.invalid 7)) ∧
    use (context .body) due (.strategy (linear 9)) = .error (.inr (.invalid 7)) ∧
    use (context .body) due (.strategy (fun _ _ => .done none)) =
      .error (.inr (.interrupted (.atStrategy 7 (.noProof due)))) := ⟨rfl,rfl,rfl⟩

end Reference.Validity.DueCases
