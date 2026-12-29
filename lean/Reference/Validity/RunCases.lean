import Reference.Validity.RunDepth
import Reference.Validity.SimplifyCases

/-! Concrete boundaries of the accepted RFC 0101 package programs.
The meter here uses unit weights. Labels identify proof descriptions,
not kernel evidence. -/
namespace Reference.Validity.RunCases
open StrategyGoal StrategyEvent StrategyBody StrategyDemand StrategyRun
open StrategyCases (x y z call maximum)
open SimplifyCases (weaker ltThree)

-- spec: logic.strategy.run logic.strategy.crate
def compiler (cap : Nat) : Compiler :=
  ⟨⟨cap,fun _ => 0⟩,
    ⟨fun k => if k.fn = 0 then .absent else .defined 3,fun n => decide (n = 0)⟩⟩

-- spec: logic.strategy.run
def due : Goal := ⟨weaker,[⟨1,ltThree x⟩]⟩
-- spec: logic.strategy.run
def changed : Goal := ⟨y,[⟨2,z⟩,⟨1,ltThree x⟩]⟩
-- spec: logic.strategy.crate
def perms : Permissions := ⟨fun _ => false,fun _ => true⟩
-- spec: logic.strategy.run
def site : Site Nat := ⟨7,due,[],perms,[]⟩

-- spec: logic.strategy.run
def finish (which : Finisher) (g : Goal) (r : Option Nat) : Program Nat :=
  .more (.builtin ⟨2,1⟩ (some (which,g))) (fun _ => .done r)

-- spec: logic.strategy.run
def attempt (c : Compiler) (p : Program Nat) :=
  execute c site (fun _ _ => p)

-- spec: logic.strategy.run logic.strategy.steps
theorem few :
    attempt (compiler 9) (StrategyDemand.orElse (finish .linear due none)
      (fun _ => finish .linear changed (some 2))) = .ok ⟨2,⟨perms,[]⟩⟩ ∧
    attempt (compiler 8) (StrategyDemand.orElse (finish .linear due none)
      (fun _ => finish .linear changed (some 2))) =
        .error (.atStrategy 7 (.interrupted (.limit 8))) := ⟨rfl,rfl⟩

-- spec: logic.strategy.run
theorem last_goal (k : Finisher) :
    attempt (compiler 10) (StrategyDemand.orElse (finish .check due none)
      (fun _ => .more (.builtin ⟨0,0⟩ none) (fun _ => finish k changed none))) =
      .error (.atStrategy 7 (.noProof changed)) ∧
    attempt (compiler 1) (.more .evaluate (fun _ => .done none)) =
      .error (.atStrategy 7 (.noProof due)) := ⟨rfl,rfl⟩

-- spec: logic.strategy.run logic.strategy.steps
theorem last_failed :
    attempt (compiler 5) (StrategyDemand.orElse (finish .compute changed none)
      (fun _ => .done none)) = .error (.atStrategy 7 (.noProof changed)) := rfl

-- spec: logic.strategy.run
theorem unknown :
    execute (compiler 1) site (fun g _ =>
      .more (.demand 9) (fun _ => finish .linear g (some 2))) =
        .error (.atStrategy 7 (.interrupted (.unknown 9))) := rfl

-- spec: logic.strategy.run logic.strategy.steps
theorem unused :
    attempt (compiler 5) (StrategyDemand.orElse (finish .linear due (some 2))
      (fun _ => .more (.demand 9) (fun _ => .done none))) = .ok ⟨2,⟨perms,[]⟩⟩ := rfl

-- spec: logic.strategy.run logic.strategy.names
theorem self :
    execute (compiler 0) {site with graph := [⟨3,3,.run⟩]}
      (fun g _ => finish .check g (some 1)) = .error (.cycle 7) := rfl

-- spec: logic.strategy.run logic.strategy.names logic.strategy.steps
theorem unvisited_cycle :
    let p := StrategyDemand.orElse (Program.done (some 2)) (fun _ => .done none)
    execute (compiler 5) {site with graph := [⟨3,4,.run⟩,⟨4,5,.call⟩,⟨5,3,.name⟩]}
      (fun _ _ => p) = .error (.cycle 7) ∧
    execute (compiler 5) {site with graph := [⟨3,3,.call⟩]}
      (fun _ _ => p) = .ok ⟨2,⟨perms,[]⟩⟩ := ⟨rfl,rfl⟩

-- spec: logic.strategy.crate
def invoke (key : Key) : Program Nat := .more (.call key) (fun _ => .done (some 2))

-- spec: logic.strategy.crate logic.strategy.run
theorem foreign :
    attempt (compiler 1) (invoke ⟨.external 4,7⟩) =
      .error (.atStrategy 7 (.interrupted (.access (.foreign 4 7)))) ∧
    attempt (compiler 1) (invoke ⟨.here,0⟩) =
      .error (.atStrategy 7 (.interrupted (.access (.missing ⟨.here,0⟩)))) ∧
    attempt (compiler 1) (invoke ⟨.std,0⟩) = .ok ⟨2,⟨perms,[]⟩⟩ := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.crate logic.strategy.run logic.strategy.steps
theorem local_std :
    let maxGoal : Goal := ⟨call 4 x (call 8 x y),[]⟩
    let split := fun g => Program.more (.call ⟨.std,2⟩) (fun _ => finish .linear g (some 2))
    execute (compiler 6) {site with goal := maxGoal}
      (fun g _ => .more (.call ⟨.here,1⟩) (fun _ => split (StrategyOpen.openNames [maximum] g))) =
      .ok ⟨2,⟨perms,[(⟨.std,2⟩,3),(⟨.here,1⟩,3)]⟩⟩ := rfl

-- spec: logic.strategy.crate logic.strategy.run
theorem std_closed :
    let k : Key := ⟨.std,8⟩
    attempt (compiler 1) (invoke k) = .ok ⟨2,⟨perms,[(k,3)]⟩⟩ ∧
    perms.unfoldable k = false := ⟨rfl,rfl⟩

-- spec: logic.strategy.crate logic.strategy.run logic.strategy.steps
theorem skipped :
    attempt (compiler 2) (StrategyDemand.orElse (invoke ⟨.here,3⟩)
      (fun _ => invoke ⟨.std,4⟩)) = .ok ⟨2,⟨perms,[(⟨.here,3⟩,3)]⟩⟩ := rfl

-- spec: logic.strategy.run
theorem ordinary :
    let check := fun (_ : Goal) => Except.ok (ε := StrategyRun.Error)
      (StrategyReport.Output.mk 2 ⟨perms,[]⟩)
    dispatch (compiler 0) site check .hole = check due ∧
    dispatch (compiler 0) site check (.written (fun g _ => finish .check g (some 2))) =
      .error (.atStrategy 7 (.interrupted (.limit 0))) := ⟨rfl,rfl⟩

end Reference.Validity.RunCases
