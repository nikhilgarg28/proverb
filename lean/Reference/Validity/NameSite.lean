import Reference.Validity.NameGraph
import Reference.Validity.StrategyRun

/-! Connect a particular names! site to the static declaration
graph and to the logical computation. The other occurrences in the
program contribute edges regardless of which branches are executed.
This judgment handles one literal list. Passing a list as a parameter
requires no new literal and performs no new name lookup. -/
namespace Reference.Validity.NameSite
open NameGrant NameGraph OpeningAccess

-- spec: logic.strategy.names logic.strategy.run
structure Context where
  caller : Caller
  current : Nat
  otherUses : Tree
  rest : Declarations
  strategyLocation : Nat
  goal : StrategyGoal.Goal
  permissions : StrategyBody.Permissions

-- spec: logic.strategy.names
def declarations (c : Context) (r : NameList.Request) : Declarations :=
  (c.current,.join c.otherUses (.names r.paths)) :: c.rest

-- spec: logic.strategy.names logic.strategy.run
def site (c : Context) (r : NameList.Request) (tokens : List Grant) : StrategyRun.Site Grant :=
  ⟨c.strategyLocation,c.goal,tokens,c.permissions,graph (declarations c r)⟩

-- spec: logic.strategy.names logic.strategy.run
def bind (c : Context) (r : NameList.Request) : Except NameList.Fault (StrategyRun.Site Grant) :=
  (NameList.select c.caller r).map (site c r)

-- spec: logic.strategy.names logic.strategy.run
def Valid (c : Context) (r : NameList.Request) (s : StrategyRun.Site Grant) :=
  NameList.Valid c.caller r s.names ∧ s = site c r s.names

-- spec: logic.strategy.names logic.strategy.run
theorem bound (c : Context) (r : NameList.Request) (s : StrategyRun.Site Grant) :
    bind c r = .ok s ↔ Valid c r s := by
  rw [bind,Valid,← NameList.selected]
  constructor
  · cases h : NameList.select c.caller r with
    | error => intro eq; contradiction
    | ok tokens =>
      intro eq
      cases Except.ok.inj eq
      exact ⟨rfl,rfl⟩
  · rintro ⟨h,eq⟩
    rw [h]
    exact congrArg Except.ok eq.symm

-- spec: logic.strategy.names logic.strategy.run
theorem projected (c : Context) (r : NameList.Request) (s : StrategyRun.Site Grant)
    (ok : Valid c r s) :
    s.graph = (edges c.current c.otherUses ++
      (s.names.map key).map (fun k => ⟨c.current,k,.name⟩)) ++ graph c.rest := by
  rw [← NameGraph.named c.caller c.current r s.names ok.1]
  exact congrArg StrategyRun.Site.graph ok.2

-- spec: logic.strategy.names
theorem denied (c : Context) (r : NameList.Request) (e : NameList.Fault) :
    bind c r = .error e ↔ NameList.Rejects c.caller r e := by
  rw [bind,← NameList.denied]
  cases NameList.select c.caller r <;> simp [Except.map]

-- spec: logic.strategy.names
def stage (c : Context) : Stage NameList.Request (StrategyRun.Site Grant) NameList.Fault :=
  ⟨Valid c,NameList.Rejects c.caller,bind c,bound c,denied c⟩

variable {P : Type}

-- spec: logic.strategy.names logic.strategy.run
def invoke (compiler : StrategyEvent.Compiler) (code : StrategyRun.Code Grant P) :
    Stage (StrategyRun.Site Grant) (StrategyReport.Output P) StrategyRun.Error :=
  ⟨fun s => StrategyRun.Valid compiler s code,fun s => StrategyRun.Rejects compiler s code,
    fun s => StrategyRun.execute compiler s code,fun s => StrategyRun.executed compiler s code,
    fun s => StrategyRun.failed compiler s code⟩

-- spec: logic.strategy.names logic.strategy.run
def pipeline (c : Context) (compiler : StrategyEvent.Compiler) (code : StrategyRun.Code Grant P) :=
  (stage c).thenDo (invoke compiler code)

-- spec: logic.strategy.names logic.strategy.run
theorem completed (c : Context) (compiler : StrategyEvent.Compiler)
    (code : StrategyRun.Code Grant P) (r : NameList.Request) (out : StrategyReport.Output P) :
    (pipeline c compiler code).check r = .ok out ↔
      ∃ s, Valid c r s ∧ StrategyRun.Valid compiler s code out :=
  (pipeline c compiler code).accepts r out

-- spec: logic.strategy.names logic.strategy.run
theorem circular (c : Context) (compiler : StrategyEvent.Compiler)
    (code : StrategyRun.Code Grant P) (r : NameList.Request) :
    (pipeline c compiler code).check r = .error (.inr (.cycle c.strategyLocation)) ↔
      (∃ tokens, NameList.Valid c.caller r tokens) ∧ Circular (declarations c r) := by
  rw [(pipeline c compiler code).errors]
  change (∃ s, Valid c r s ∧ StrategyRun.Rejects compiler s code (.cycle c.strategyLocation)) ↔ _
  have same := (StrategyCycle.detected (graph (declarations c r))).symm.trans
    (NameGraph.detected (declarations c r))
  constructor
  · rintro ⟨s,⟨ok,eq⟩,bad⟩
    rw [eq] at bad
    exact ⟨⟨_,ok⟩,same.mp bad.1⟩
  · rintro ⟨⟨tokens,ok⟩,bad⟩
    exact ⟨site c r tokens,⟨ok,rfl⟩,same.mpr bad,rfl⟩

-- spec: logic.strategy.names logic.strategy.run
theorem receives (c : Context) (compiler : StrategyEvent.Compiler)
    (code : StrategyRun.Code Grant P) (r : NameList.Request) (out : StrategyReport.Output P)
    (ok : (pipeline c compiler code).check r = .ok out) :
    ∃ us, us.map key = r.paths.map Path.key ∧
      StrategyReport.report compiler (StrategyEvent.start compiler c.goal c.permissions)
        (code c.goal us) = .ok out := by
  obtain ⟨s,⟨yes,eq⟩,valid⟩ := (completed ..).mp ok
  rw [eq] at valid
  exact ⟨s.names,NameList.uses _ _ _ yes.2.2,(StrategyReport.reported ..).mpr valid.2⟩

end Reference.Validity.NameSite
