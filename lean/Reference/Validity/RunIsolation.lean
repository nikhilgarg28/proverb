import Reference.Validity.StrategyRun

/-! Machine load and unobserved code are not inputs to a verdict.
Even two catalogs can disagree on functions outside the demanded
trace. Agreement includes the first failing lookup, if any. -/
namespace Reference.Validity.RunIsolation
open StrategyBody StrategyEvent StrategyTrace StrategyDemand StrategyRun
variable {N P : Type}

-- spec: logic.strategy.run logic.strategy.crate
theorem same_step (c d : Compiler) (s : State) (e : Event) (meter : c.meter = d.meter)
    (calls : ∀ k, e = .call k → fetch c.catalog k = fetch d.catalog k) :
    advance c s e = advance d s e := by
  cases e with
  | call k => simp only [advance,meter,calls k rfl]
  | _ => simp only [advance,meter]

-- spec: logic.strategy.run logic.strategy.crate
theorem same_trace (c d : Compiler) (s : State) (es : List Event)
    (meter : c.meter = d.meter)
    (calls : ∀ k, .call k ∈ es → fetch c.catalog k = fetch d.catalog k) :
    audit c s es = audit d s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [audit,audit,same_step c d s e meter (fun k eq => calls k (eq ▸ List.mem_cons_self))]
    cases advance d s e with
    | error => rfl
    | ok u => exact ih u (fun k h => calls k (.tail _ h))

-- spec: logic.strategy.run logic.strategy.crate
theorem invariant (c d : Compiler) (site : Site N) (p q : Code N P)
    (meter : c.meter = d.meter)
    (steps : events (p site.goal site.names) = events (q site.goal site.names))
    (result : answer (p site.goal site.names) = answer (q site.goal site.names))
    (calls : ∀ k, .call k ∈ events (p site.goal site.names) → fetch c.catalog k = fetch d.catalog k) :
    execute c site p = execute d site q := by
  have start_eq : start c site.goal site.permissions = start d site.goal site.permissions :=
    by simp [start,meter]
  have same : run c (start c site.goal site.permissions) (p site.goal site.names) =
      run d (start d site.goal site.permissions) (q site.goal site.names) := by
    rw [trace,trace,same_trace c d _ _ meter calls,start_eq,steps,result]
  simp only [execute,StrategyReport.report,same]

-- spec: logic.strategy.run
theorem rejected_work (c : Compiler) (s : State) (p : Program P) (f : Fault)
    (bad : run c s p = .error f) :
    ∃ pre e rest u, events p = pre ++ e :: rest ∧
      (pre.map weight).sum ≤ s.remaining ∧
      Path c s pre u ∧ StrategyEvent.Rejects c u e f := by
  obtain ⟨pre,e,rest,u,eq,path,no⟩ := (StrategyDemand.failed ..).mp bad
  exact ⟨pre,e,rest,u,eq,(bounded _ _ _ _ path).2,path,no⟩

-- spec: logic.strategy.run
theorem unknown (c : Compiler) (site : Site N) (code : Code N P) (x : Nat) :
    execute c site code = .error (.atStrategy site.location (.interrupted (.unknown x))) ↔
      ¬ StrategyCycle.Cycle site.graph ∧ ∃ pre rest u,
        events (code site.goal site.names) = pre ++ .demand x :: rest ∧
        Path c (start c site.goal site.permissions) pre u ∧ 0 < u.remaining := by
  rw [StrategyRun.failed]
  simp only [StrategyRun.Rejects,StrategyReport.Rejects,Stops,StrategyEvent.Rejects,
    eq_self,true_and]
  constructor
  · rintro ⟨ok,pre,e,rest,u,eq,path,paid,rfl⟩
    exact ⟨ok,pre,rest,u,eq,path,paid⟩
  · rintro ⟨ok,pre,rest,u,eq,path,paid⟩
    exact ⟨ok,pre,_,rest,u,eq,path,paid,rfl⟩

end Reference.Validity.RunIsolation
