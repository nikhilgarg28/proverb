import Reference.Validity.JoinValueTruth
import Reference.Validity.JoinFactExamples

/-! The two maximum examples introduce a new result binding.
The controls exercise a branch assignment to a listed local and
explicitly transported proof entries. -/
namespace Reference.Validity.JoinValueCases
open VersionPath VersionRead JoinValue JoinValuePlan JoinFactExamples JoinFactWhile
open JoinFactMerge JoinFactFresh

-- spec: elab.join.value
def output := place 3
-- spec: elab.join.value
def test := both 10 (name 1) (name 2)
-- spec: elab.join.value
def arg (n : Nat) : Statement := .ref (place n,0)
-- spec: elab.join.value
def atArm (n : Nat) (ws : List Place) : Jump :=
  ⟨fun p => if p = output then some (arg n) else none,ws⟩

-- spec: elab.join.value
def branch (left right : Jump) : Input :=
  ⟨test,fun _ => 0,fun _ => 5,some left,some right⟩

-- spec: elab.join.value
def pair (a b : Nat) : Equation :=
  ⟨(output,5),read (fun _ => 0) test,arg a,arg b⟩

-- spec: elab.join.value
theorem written :
    emit (branch (atArm 2 [output]) (atArm 1 [output])) [output] = [pair 2 1] ∧
    emit (branch (atArm 2 [output]) (atArm 3 [])) [output] = [pair 2 3] ∧
    emit (branch (atArm 3 []) (atArm 1 [output])) [output] = [pair 3 1] :=
  ⟨rfl,rfl,rfl⟩

-- spec: elab.join.value
theorem absent_side :
    emit {branch (atArm 2 [output]) (atArm 1 []) with no := none} [output] = [] ∧
    emit (branch (atArm 2 [output]) ⟨fun _ => none,[]⟩) [output] = [] ∧
    emit (branch (atArm 2 [place 1]) (atArm 1 [place 2])) [output] = [] := ⟨rfl,rfl,rfl⟩

-- spec: elab.join.value logic.version
theorem old_guard :
    equation (branch (atArm 2 [output,place 1]) (atArm 1 [output])) output =
      some (pair 2 1) ∧
    (pair 2 1).condition ≠ read (fun _ => 5) test := ⟨rfl,by decide⟩

-- spec: elab.join.value
def left := both 11 (name 1) (name 3)
-- spec: elab.join.value
def right := both 11 (name 2) (name 3)

-- spec: elab.join.value logic.facts.exits
def paths (a b : Nat) : List Edge :=
  [⟨.branch,[.learn .condition test,.learn .currentValue (both 5 (name 3) (name a))]⟩,
   ⟨.branch,[.learn .condition (negated test),.learn .currentValue (both 5 (name 3) (name b))]⟩]

-- spec: elab.join.value
def noPlace (a b : Nat) := emit (branch (atArm a []) (atArm b [])) [output]

-- spec: elab.join.value logic.facts.exits
theorem maximum :
    noPlace 2 1 = [] ∧ availableAt left (paths 2 1) = .error () ∧
      availableAt right (paths 2 1) = .error () := ⟨rfl,rfl,rfl⟩

-- spec: elab.join.value logic.facts.exits
theorem reversed :
    noPlace 1 2 = [] ∧ availableAt left (paths 1 2) = .error () ∧
      availableAt right (paths 1 2) = .error () ∧ ¬ (7 ≤ (if 4 < 7 then 4 else 7)) :=
  ⟨rfl,rfl,rfl,by decide⟩

-- spec: elab.join.value logic.facts.exits
def exportBounds : List Edge :=
  (paths 2 1).map fun e => {e with events := .learn .kept left :: .learn .kept right :: e.events}

-- spec: elab.join.value logic.facts.exits
theorem with_evidence :
    availableAt left exportBounds = .ok () ∧ availableAt right exportBounds = .ok () :=
  ⟨rfl,rfl⟩

-- spec: elab.join.value
theorem valid_bounds (a b : Nat) :
    let result := if a < b then b else a
    a ≤ result ∧ b ≤ result := by
  dsimp
  split
  · next h => exact ⟨Nat.le_of_lt h,Nat.le_refl _⟩
  · next h => exact ⟨Nat.le_refl _,Nat.le_of_not_gt h⟩

end Reference.Validity.JoinValueCases
