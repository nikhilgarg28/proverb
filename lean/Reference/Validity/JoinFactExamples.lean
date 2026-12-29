import Reference.Validity.JoinFactWhile
import Reference.Validity.StmtBlock

/-! Exact proposition lookups at the exits in chapter 5. Current-value equalities come from the resolved assignments. A for-loop index has its own identity, even on an edge where its value was copied to another local. -/
namespace Reference.Validity.JoinFactExamples
open JoinFactLoop JoinFactFresh JoinFactPath JoinFactMerge JoinFactWhile

-- spec: logic.facts.exits
def place (n : Nat) : VersionPath.Place := ⟨n,[]⟩

-- spec: logic.facts.exits
def name (n : Nat) : Fact := .ref (place n)

-- spec: logic.facts.exits
def both (op : Nat) (p q : Fact) : Fact := .app (.app (.rigid op) p) q

-- spec: logic.facts.exits
def anyScope : Context := ⟨[],[],fun _ => true⟩

-- spec: logic.facts.exits
def availableAt (p : Fact) (xs : List Edge) :=
  (JoinFactWhile.stage anyScope p).check xs

-- spec: logic.facts.exits
def small := both 1 (name 2) (.rigid 5)
-- spec: logic.facts.exits
def large := both 2 (name 2) (.rigid 5)
-- spec: logic.facts.exits
def bound := both 1 (name 1) (name 2)
-- spec: logic.facts.exits
def either := both 3 (name 1) (name 2)
-- spec: logic.facts.exits
def guardBoth := both 4 bound (name 3)
-- spec: logic.facts.exits
def assign := both 5 (name 1) (name 2)

-- spec: logic.facts.exits elab.join
theorem common :
    availableAt assign [
      ⟨.branch,[.learn .currentValue assign,.write (place 1)]⟩,
      ⟨.branch,[.learn .currentValue assign,.write (place 1)]⟩] = .ok () ∧
    availableAt (negated large) [
      ⟨.returned,[]⟩,⟨.branch,[.learn .condition (negated large)]⟩,
      ⟨.returned,[]⟩,⟨.branch,[.learn .condition (negated large)]⟩] = .ok () ∧
    availableAt small [
      ⟨.broken,[.learn .condition small]⟩,⟨.back,[]⟩,
      ⟨.broken,[.learn .condition small]⟩] = .ok () ∧
    availableAt small [
      ⟨.broken,[.learn .condition small]⟩,⟨.returned,[]⟩,
      ⟨.iteration,[.learn .condition small]⟩] = .ok () := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.facts.exits logic.facts.loop-exit elab.loop.writes
theorem writes_other :
    availableAt (negated either)
      [⟨.back,[.write (place 1)]⟩,falseEdge either [.write (place 3)]] = .ok () := rfl

-- spec: logic.facts.exits logic.facts.loop-exit
theorem kept :
    availableAt (negated bound) [⟨.back,[.write (place 1)]⟩,falseEdge bound []] =
      .ok () := rfl

-- spec: logic.facts.exits logic.facts.loop-exit
theorem breaks :
    availableAt (negated guardBoth) [⟨.broken,[.learn .condition guardBoth]⟩,
      ⟨.back,[.write (place 1)]⟩,falseEdge guardBoth []] = .error () := rfl

-- spec: logic.facts.exits logic.facts.loop-exit elab.loop.writes
theorem writes :
    availableAt (negated either)
      [⟨.back,[.write (place 1)]⟩,falseEdge either [.write (place 1)]] = .error () := rfl

-- spec: logic.facts.exits
def range (i : Nat) : Fact := both 1 (name i) (.rigid 10)

/-- The checked copy puts the branch comparison in the exit vocabulary.
The loop-local range statement is not an eligible source for transport. -/
-- spec: logic.facts.exits
def transport (a : Action) : List Action :=
  match a with
  | .learn .condition p =>
    [.learn .currentValue (VersionRead.subst (fun r =>
      if r = place 0 then place 1 else r) p)]
  | _ => []

-- spec: logic.facts.exits
theorem private_range (p : Fact) : transport (.learn .localStatement p) = [] := rfl

-- spec: logic.facts.exits
def copied : List Edge :=
  let inner := [Action.learn .condition (both 1 (name 0) (name 2)),
    .learn .localStatement (range 0)]
  [⟨.broken,inner.flatMap transport ++ .write (place 1) :: inner⟩,
   ⟨.returned,[]⟩]

-- spec: logic.facts.exits
def outside : Context := ⟨[],[],fun n => decide (n ≠ 0)⟩

-- spec: logic.facts.exits
theorem gone :
    (JoinFactWhile.stage outside bound).check copied = .ok () ∧
    (JoinFactWhile.stage outside (range 1)).check copied = .error () ∧
    (JoinFactWhile.stage outside (range 0)).check
      [⟨.broken,[.learn .pattern (range 0)]⟩] = .error () := ⟨rfl,rfl,rfl⟩

-- spec: logic.facts.exits elab.join
theorem form :
    availableAt small [⟨.branch,[.learn .condition small]⟩,
      ⟨.branch,[.learn .condition (negated large)]⟩] = .error () := rfl

-- spec: logic.facts.exits logic.facts.loop-exit
theorem whole :
    availableAt (negated guardBoth) [falseEdge guardBoth []] = .ok () ∧
    availableAt (negated (name 3)) [falseEdge guardBoth []] = .error () := ⟨rfl,rfl⟩

-- spec: logic.facts.exits elab.loop.writes
theorem back_only :
    let c := {anyScope with before := [bound]}
    let back : Edge := ⟨.back,[.write (place 1)]⟩
    (JoinFactWhile.stage c bound).check [back,⟨.branch,[]⟩] = .error () ∧
    (JoinFactWhile.stage c bound).check [⟨.returned,back.events⟩,⟨.branch,[]⟩] = .ok () ∧
    (JoinFactWhile.stage {c with kept := [bound]} bound).check [back,⟨.branch,[]⟩] =
      .ok () := ⟨rfl,rfl,rfl⟩

-- spec: logic.facts.exits ops.statement.result
theorem lexical (i : Top) (p : Fact) (inner outer : StmtBlock.Facts) :
    StmtBlock.step [inner,outer] (.leave []) = .ok [outer] ∧
    query i p [.learn .localStatement p] = available i p ∧
    Has i [.learn .kept p] p ∧ Has i [.learn .promised p] p :=
  ⟨StmtBlock.lexical ..,ends ..,(step ..).mpr (.inl .kept),
    (step ..).mpr (.inl .promised)⟩

end Reference.Validity.JoinFactExamples
