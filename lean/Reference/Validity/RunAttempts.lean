import Reference.Validity.RunCases

/-! Control flow of one_by_one from a-few-tries. A finishing answer
records its obligations as in SplitCases. Arithmetic is checked on
those leaves separately. The example catalog models
split and or_else as single std bodies. Each invocation of the
recursive strategy reads its local body, even on a repeated call. -/
namespace Reference.Validity.RunAttempts
open StrategyTerm StrategyGoal StrategyEvent StrategyDemand StrategyOpen
open StrategyCases (x y call maximum)
open RunCases (compiler perms)

-- spec: logic.strategy.run
abbrev Leaves := Goal × Goal

-- spec: logic.strategy.run logic.strategy.steps
def linear (g : Goal) (k : Unit → Program Leaves) :=
  Program.more (.builtin ⟨2,1⟩ (some (.linear,g))) k

-- spec: logic.strategy.run logic.strategy.steps logic.strategy.crate
def split (g : Goal) : Program Leaves :=
  .more (.call ⟨.std,2⟩) fun _ =>
    match BranchGoals.plan (SplitCases.site 3) g .auto with
    | none => .done none
    | some pair =>
      linear pair.yes fun _ => linear pair.no fun _ => .done (some (pair.yes,pair.no))

-- spec: logic.strategy.run logic.strategy.steps logic.strategy.crate
def oneByOne (g : Goal) : List Lookup → Program Leaves
  | [] => split g
  | f :: fs =>
    .more (.call ⟨.std,8⟩) fun _ =>
      StrategyDemand.orElse (linear g (fun _ => .done none)) fun _ =>
        .more (.builtin ⟨1,0⟩ none) fun _ =>
          .more (.call ⟨.here,1⟩) fun _ => oneByOne (openNames [f] g) fs

-- spec: logic.strategy.run
def want : Goal := ⟨call 4 x (call 8 x y),[]⟩

-- spec: logic.strategy.run
def side (b : Bool) : Goal :=
  ⟨call 4 x (if b then y else x),[⟨3,BranchGoals.sign (SplitCases.site 3) (call 4 x y) b⟩]⟩

-- spec: logic.strategy.run logic.strategy.steps logic.strategy.crate
theorem in_order :
    let request : StrategyRun.Site Lookup := ⟨7,want,[maximum],perms,[]⟩
    StrategyRun.execute (compiler 11) request (fun g names =>
      .more (.builtin ⟨1,0⟩ none) (fun _ => split (openNames names g))) =
      .ok ⟨(side true,side false),⟨perms,[(⟨.std,2⟩,3)]⟩⟩ := rfl

-- spec: logic.strategy.run logic.strategy.steps logic.strategy.crate
theorem opened :
    let request : StrategyRun.Site Lookup := ⟨7,want,[maximum],perms,[⟨1,2,.run⟩]⟩
    StrategyRun.execute (compiler 19) request (fun g names =>
      .more (.call ⟨.here,1⟩) (fun _ => oneByOne g names)) =
      .ok ⟨(side true,side false),⟨perms,[(⟨.std,2⟩,3),(⟨.here,1⟩,3),
        (⟨.std,8⟩,3),(⟨.here,1⟩,3)]⟩⟩ := rfl

-- spec: logic.strategy.run logic.strategy.steps
theorem arithmetic (a b : Nat) (yes : Bool) (sign : yes = true ↔ a ≤ b) :
    a ≤ if yes then b else a := by
  cases yes with
  | true => exact sign.mp rfl
  | false => exact Nat.le_refl _

-- spec: logic.strategy.run logic.strategy.crate
theorem recheck :
    let old : List (StrategyBody.Key × Nat) := [(⟨.std,2⟩,3),(⟨.here,1⟩,3),
        (⟨.std,8⟩,3),(⟨.here,1⟩,3)]
    let update := fun n => StrategyBody.Catalog.mk
      (fun k => .defined (if k.fn = n then 4 else 3)) (compiler 19).catalog.builtin
    StrategyReads.changed (update 8) old = true ∧
    StrategyReads.changed (update 1) old = true ∧
    StrategyReads.changed (update 4) old = false := ⟨rfl,rfl,rfl⟩

end Reference.Validity.RunAttempts
