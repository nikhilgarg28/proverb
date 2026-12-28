import Reference.Validity.StrategyReads
import Reference.Validity.StrategyCycle

/-! Entry point after ordinary resolution and totality. The logical
computation depends on the goal and supplied names. An unknown value
needed for a step is a demand, never a compiler-time choice of value.
The declaration graph covers all syntactic dependencies, including
ones whose computation may never be forced. -/
namespace Reference.Validity.StrategyRun
open StrategyGoal StrategyBody StrategyEvent StrategyDemand StrategyReport StrategyCycle
variable {N P : Type}

-- spec: logic.strategy.run
abbrev Code (N P : Type) := Goal → List N → Program P

-- spec: logic.strategy.run logic.strategy.crate logic.strategy.names
structure Site (N : Type) where
  location : Nat
  goal : Goal
  names : List N
  permissions : Permissions
  graph : List Edge

-- spec: logic.strategy.run logic.strategy.names
inductive Error where
  | cycle (location : Nat)
  | atStrategy (location : Nat) (problem : Problem)

-- spec: logic.strategy.run logic.strategy.names logic.strategy.crate
def execute (c : Compiler) (site : Site N) (code : Code N P) : Except Error (Output P) :=
  if cyclic site.graph then .error (.cycle site.location) else
    (report c (start c site.goal site.permissions) (code site.goal site.names)).mapError
      (.atStrategy site.location)

-- spec: logic.strategy.run logic.strategy.names logic.strategy.crate
def Valid (c : Compiler) (site : Site N) (code : Code N P) (out : Output P) : Prop :=
  ¬ Cycle site.graph ∧
  StrategyReport.Valid c (start c site.goal site.permissions) (code site.goal site.names) out

-- spec: logic.strategy.run logic.strategy.names logic.strategy.crate
def Rejects (c : Compiler) (site : Site N) (code : Code N P) : Error → Prop
  | .cycle loc => Cycle site.graph ∧ site.location = loc
  | .atStrategy loc issue => ¬ Cycle site.graph ∧ site.location = loc ∧
      StrategyReport.Rejects c (start c site.goal site.permissions) (code site.goal site.names) issue

-- spec: logic.strategy.run logic.strategy.names logic.strategy.crate
theorem executed (c : Compiler) (site : Site N) (code : Code N P) (out : Output P) :
    execute c site code = .ok out ↔ Valid c site code out := by
  rw [execute,Valid,← detected,← reported]
  cases cyclic site.graph <;>
    cases report c (start c site.goal site.permissions) (code site.goal site.names) <;>
    simp [Except.mapError]

-- spec: logic.strategy.run logic.strategy.names logic.strategy.crate
theorem failed (c : Compiler) (site : Site N) (code : Code N P) (err : Error) :
    execute c site code = .error err ↔ Rejects c site code err := by
  cases err <;> simp only [execute,Rejects,← detected,← rejected] <;>
    cases cyclic site.graph <;>
    cases report c (start c site.goal site.permissions) (code site.goal site.names) <;>
    simp [Except.mapError]

-- spec: logic.strategy.run logic.strategy.names logic.strategy.crate
def stage (P : Type) (c : Compiler) (site : Site N) : Stage (Code N P) (Output P) Error :=
  ⟨Valid c site,Rejects c site,execute c site,executed c site,failed c site⟩

-- spec: logic.strategy.run logic.strategy.names
theorem before_run (c : Compiler) (site : Site N) (code : Code N P)
    (bad : Cycle site.graph) : execute c site code = .error (.cycle site.location) :=
  (failed ..).mpr ⟨bad,rfl⟩

-- spec: logic.strategy.run
theorem independent (c : Compiler) (site : Site N) (p q : Code N P)
    (same : p site.goal site.names = q site.goal site.names) :
    execute c site p = execute c site q := by simp only [execute,same]

-- spec: logic.strategy.run
theorem left_to_prove (c : Compiler) (site : Site N) (code : Code N P) (g : Goal) :
    execute c site code = .error (.atStrategy site.location (.noProof g)) ↔
      ¬ Cycle site.graph ∧
      (∃ u, StrategyTrace.Path c (start c site.goal site.permissions)
        (events (code site.goal site.names)) u) ∧
      answer (code site.goal site.names) = none ∧
      Last site.goal (events (code site.goal site.names)) g := by
  simp only [failed,Rejects,StrategyReport.Rejects,start,true_and,eq_self]

-- spec: logic.strategy.run
theorem limit (c : Compiler) (site : Site N) (code : Code N P) (out : Output P)
    (ok : execute c site code = .ok out) :
    ((events (code site.goal site.names)).map weight).sum ≤ c.meter.limit := by
  obtain ⟨_,_,path,_⟩ := (executed ..).mp ok
  exact (StrategyTrace.bounded _ _ _ _ path).2

-- spec: logic.strategy.run
inductive Request (N P : Type) where
  | hole
  | omitted
  | written (code : Code N P)

-- spec: logic.strategy.run
def dispatch (c : Compiler) (site : Site N)
    (ordinary : Goal → Except Error (Output P)) : Request N P → Except Error (Output P)
  | .hole | .omitted => ordinary site.goal
  | .written code => execute c site code

-- spec: logic.strategy.run
theorem bypass (c d : Compiler) (site : Site N) (ordinary : Goal → Except Error (Output P)) :
    dispatch c site ordinary .hole = ordinary site.goal ∧
    dispatch d site ordinary .omitted = ordinary site.goal := ⟨rfl,rfl⟩

end Reference.Validity.StrategyRun
