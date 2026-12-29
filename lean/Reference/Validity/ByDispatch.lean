import Reference.Validity.ByLookup

/-! The checked slot combines type-directed lookup with elaboration
at a supplied goal. Written check and an implicit hole use the very
same description and kernel. Only the former pays the strategy meter. -/
namespace Reference.Validity.ByDispatch
open ByLookup StrategyGoal StrategyStore DueUse StrategyEvent
variable {N P : Type}

-- spec: logic.prove.strategy
def obligation (c : Context N P) (g : Goal) : Stage (Argument N P) Entry DueUse.Error :=
  ⟨fun a => DueUse.Valid c ⟨g,a⟩,fun a => DueUse.Rejects c ⟨g,a⟩,
    fun a => applyAt c ⟨g,a⟩,fun a => accepted c ⟨g,a⟩,fun a => rejected c ⟨g,a⟩⟩

-- spec: logic.prove.strategy
def stage (lib : Library N P) (scope : Scope N P) (c : Context N P) (g : Goal) :=
  (ByLookup.stage lib scope c.builder).thenDo (obligation c g)

-- spec: logic.prove.strategy
theorem completed (lib : Library N P) (scope : Scope N P) (c : Context N P) (g : Goal)
    (r : Request N P) (e : Entry) :
    (stage lib scope c g).check r = .ok e ↔
      ∃ a, ByLookup.Valid lib scope c.builder r a ∧ DueUse.Valid c ⟨g,a⟩ e :=
  (stage lib scope c g).accepts r e

-- spec: logic.prove.strategy logic.strategy.erase
theorem checked (lib : Library N P) (scope : Scope N P) (c : Context N P) (g : Goal)
    (r : Request N P) (e : Entry) (yes : (stage lib scope c g).check r = .ok e) :
    c.builder.check g e.term = true ∧ c.place = e.place := by
  obtain ⟨a,_,ok⟩ := (completed ..).mp yes
  cases a with
  | proof => exact ok.2
  | strategy =>
    obtain ⟨_,_,_,kept⟩ := ok
    exact kept

-- spec: logic.prove.strategy logic.strategy.run
theorem implicit_iff (lib : Library N P) (scope : Scope N P) (c : Context N P) (g : Goal)
    (kind : Omission) (e : Entry) :
    (stage lib scope c g).check (.implicitCheck kind) = .ok e ↔
      ∃ p, (lib.check g).2 = some p ∧
        StrategyStore.Valid c.builder g c.place ⟨p,⟨c.permissions,[]⟩⟩ e := by
  simp only [completed,ByLookup.Valid,exists_eq_left,DueUse.Valid,ordinary,kernel,
    Option.bind_eq_some_iff,StoredProof.recovered,StrategyStore.Valid]
  simp
  constructor
  · rintro ⟨⟨p,a,b⟩,rest⟩
    exact ⟨p,a,b,rest⟩
  · rintro ⟨p,a,b,rest⟩
    exact ⟨⟨p,a,b⟩,rest⟩

-- spec: logic.prove.strategy logic.strategy.steps
theorem search (lib : Library N P) (scope : Scope N P) (c : Context N P) (g : Goal)
    (pos : ByArgument.Position) (free : scope .search = none) :
    (stage lib scope c g).check (.name pos .search) =
    (stage lib scope c g).check (.expression ⟨pos,.closure true true,
      .logical [.goal] .optionProof (fun goal _ => finish .search goal (lib.search goal []))⟩) := by
  simp only [stage,Stage.thenDo,ByLookup.stage,Stage.ofDecision,builtin lib scope _ pos _ free]
  cases pos <;> rfl

-- spec: logic.prove.strategy logic.strategy.run logic.strategy.steps
theorem finished (lib : Library N P) (c : Context N P) (g : Goal) (k : Finisher)
    (acyclic : StrategyCycle.cyclic c.graph = false)
    (fits : units c.compiler.meter (.builtin (method lib g k).1 (some (k,g))) ≤ c.compiler.meter.limit)
    (out : StrategyReport.Output P) :
    StrategyRun.Valid c.compiler (site c g) (standard lib k) out ↔
      (method lib g k).2 = some out.description ∧ out.context = ⟨c.permissions,[]⟩ := by
  rcases out with ⟨p,x⟩
  rw [← StrategyRun.executed]
  simp only [site,StrategyRun.execute,acyclic,standard,finish,
    StrategyReport.report,StrategyDemand.run,advance,start,ite_eq_left fits]
  cases (method lib g k).2 <;> simp [Except.mapError,eq_comm]

-- spec: logic.prove.strategy logic.strategy.run logic.strategy.steps
theorem check_iff (lib : Library N P) (scope : Scope N P) (c : Context N P) (g : Goal)
    (pos : ByArgument.Position) (free : scope .check = none) (kind : Omission)
    (acyclic : StrategyCycle.cyclic c.graph = false)
    (fits : units c.compiler.meter (.builtin (lib.check g).1 (some (.check,g))) ≤ c.compiler.meter.limit)
    (e : Entry) :
    (stage lib scope c g).check (.name pos .check) = .ok e ↔
    (stage lib scope c g).check (.implicitCheck kind) = .ok e := by
  rw [implicit_iff,completed]
  simp only [← resolved,builtin lib scope _ pos _ free,Except.ok.injEq,exists_eq_left',
    DueUse.Valid,finished lib c g .check acyclic fits,method]
  constructor
  · rintro ⟨⟨p,x⟩,⟨found,eq⟩,valid⟩
    change x = _ at eq
    subst x
    exact ⟨p,found,valid⟩
  · rintro ⟨p,found,valid⟩
    exact ⟨⟨p,⟨c.permissions,[]⟩⟩,⟨found,rfl⟩,valid⟩

end Reference.Validity.ByDispatch
