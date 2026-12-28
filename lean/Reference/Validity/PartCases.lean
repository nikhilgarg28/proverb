import Reference.Validity.SplitCases
import Reference.Validity.PartSound

namespace Reference.Validity.PartCases
open StrategyTerm StrategyGoal StrategyParts BranchGoals
open StrategyCases (x y call maximum)
open SplitCases (test site leaf)

-- spec: logic.strategy.steps
def byOrder (f : Frame) : Option (Proof (Proof Frame)) :=
  run (site 2) f (.intro (fun h => run (site 3) h (.byCases .auto leaf leaf)))

-- spec: logic.strategy.steps
def premise (left : Bool) := if left then test else call 15 y x

-- spec: logic.strategy.steps
def half (left : Bool) : Source :=
  .pair (.bind none) (premise left) (.pair .same (call 8 x y) (if left then y else x))

-- spec: logic.strategy.steps
def goal (fs : List Fact) : Frame :=
  ⟨StrategyOpen.openNames [maximum] ⟨.pair .both (half true) (half false),fs⟩,[]⟩

-- spec: logic.strategy.steps
def subgoal (fs : List Fact) (left b : Bool) : Frame :=
  ⟨⟨.pair .same (if b then y else x) (if left then y else x),
    ⟨3,sign (site 3) test b⟩ :: ⟨2,premise left⟩ :: fs⟩,[]⟩

-- spec: logic.strategy.steps
def arm (fs : List Fact) (left : Bool) : Proof (Proof Frame) :=
  .intro none (.branches test (subgoal fs left true) (subgoal fs left false))

-- spec: logic.strategy.steps
theorem parts (fs : List Fact) :
    run (site 1) (goal fs) (.both byOrder byOrder) =
      some (.halves (arm fs true) (arm fs false)) := rfl

-- spec: logic.strategy.steps
theorem arithmetic (a b : Nat) (left branch : Bool)
    (prem : if left then a ≤ b else b < a)
    (sign : (branch = true ↔ a ≤ b)) :
    (if branch then b else a) = (if left then b else a) := by
  cases left <;> cases branch <;> simp_all
  exact False.elim (Nat.not_le_of_gt prem sign)

-- spec: logic.strategy.steps
theorem three (a b c : Nat) (first second : Bool) (inner : first = true ↔ a ≤ b)
    (outer : second = true ↔ (if first then b else a) ≤ c) :
    a ≤ (if second then c else if first then b else a) := by
  have mid : a ≤ if first then b else a := by
    cases first with
    | false => exact Nat.le_refl _
    | true => exact inner.mp rfl
  cases second with
  | true => exact Nat.le_trans mid (outer.mp rfl)
  | false => exact mid

-- spec: logic.strategy.steps logic.strategy.goal logic.strategy.term
theorem introduce (t p : Source) (facts : List Fact) (locals : List (Nat × Source)) (i : Nat) :
    let all : Frame := ⟨⟨.pair (.bind (some i)) t p,facts⟩,locals⟩
    let imp : Frame := ⟨⟨.pair (.bind none) t p,facts⟩,locals⟩
    run (site 3) all (.intro leaf) = some (.intro (some i) ⟨⟨p,facts⟩,(i,t) :: locals⟩) ∧
    run (site 3) imp (.intro leaf) = some (.intro none ⟨⟨p,⟨3,t⟩ :: facts⟩,locals⟩) ∧
    want all.goal = .pair (.bind ()) (describe [] t) (describe [some i] p) ∧
    want imp.goal = .pair (.bind ()) (describe [] t) (describe [none] p) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.strategy.steps logic.strategy.term
theorem released (i : Nat) (domain : Source) :
    let g : Goal := ⟨.pair (.bind (some i)) domain (.leaf (.ref i)),[]⟩
    want g = .pair (.bind ()) (describe [] domain) (.leaf (.bound 0)) ∧
    want (extend (site 0) ⟨g,[]⟩ (some i) domain (.leaf (.ref i))).goal =
      .leaf (.free (.ref i)) := by
  simp [want,extend,describe,expose,index]

-- spec: logic.strategy.steps
theorem one_missing (fs : List Fact) :
    run (site 1) (goal fs) (.both byOrder (fun _ => none)) = none ∧
    run (site 1) (goal fs) (.both (fun _ => none) byOrder) = none := ⟨rfl,rfl⟩

end Reference.Validity.PartCases
