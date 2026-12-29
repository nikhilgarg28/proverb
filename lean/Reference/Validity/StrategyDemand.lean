import Reference.Validity.StrategyTrace

/-! A demand is the next observation of an already typed, total
logical computation. The rest is suspended. Its complete trace is
used to specify the judgment, never to run the bounded interpreter. -/
namespace Reference.Validity.StrategyDemand
open StrategyEvent StrategyTrace
variable {P : Type}

-- spec: logic.strategy.run
inductive Program (P : Type) where
  | done (answer : Option P)
  | more (event : Event) (next : Unit → Program P)

-- spec: logic.strategy.run
def events : Program P → List Event
  | .done _ => []
  | .more e next => e :: events (next ())

-- spec: logic.strategy.run
def answer : Program P → Option P
  | .done r => r
  | .more _ next => answer (next ())

-- spec: logic.strategy.run
structure Receipt (P : Type) where
  state : State
  result : Option P

-- spec: logic.strategy.run logic.strategy.crate
def run (c : Compiler) (s : State) : Program P → Except Fault (Receipt P)
  | .done r => .ok ⟨s,r⟩
  | .more e next =>
    match advance c s e with
    | .error f => .error f
    | .ok u => run c u (next ())

-- spec: logic.strategy.run logic.strategy.crate
theorem trace (c : Compiler) (s : State) (p : Program P) :
    run c s p = (audit c s (events p)).map (fun u => ⟨u,answer p⟩) := by
  induction p generalizing s with
  | done => rfl
  | more e next ih =>
    rw [run,events,audit,answer]
    cases advance c s e with
    | error => rfl
    | ok u => exact ih () u

-- spec: logic.strategy.run logic.strategy.crate
def Valid (c : Compiler) (s : State) (p : Program P) (r : Receipt P) :=
  Path c s (events p) r.state ∧ answer p = r.result

-- spec: logic.strategy.run logic.strategy.crate
theorem ran (c : Compiler) (s : State) (p : Program P) (r : Receipt P) :
    run c s p = .ok r ↔ Valid c s p r := by
  cases r
  rw [trace,Valid,← audited]
  cases audit c s (events p) <;> simp [Except.map]

-- spec: logic.strategy.run logic.strategy.crate
theorem failed (c : Compiler) (s : State) (p : Program P) (f : Fault) :
    run c s p = .error f ↔ Stops c s (events p) f := by
  rw [trace,← stopped]
  cases audit c s (events p) <;> simp [Except.map]

-- spec: logic.strategy.run logic.strategy.crate
def stage (P : Type) (c : Compiler) (s : State) : Stage (Program P) (Receipt P) Fault :=
  ⟨Valid c s,fun p => Stops c s (events p),run c s,ran c s,failed c s⟩

-- spec: logic.strategy.run
theorem finite (c : Compiler) (s : State) (p : Program P) (r : Receipt P)
    (yes : run c s p = .ok r) :
    (events p).length ≤ ((events p).map weight).sum ∧
      ((events p).map weight).sum ≤ s.remaining :=
  bounded c s _ _ ((ran ..).mp yes).1

-- spec: logic.strategy.run
theorem untouched (c : Compiler) (s : State) (e : Event) (f : Fault)
    (bad : StrategyEvent.Rejects c s e f) (rest : Unit → Program P) :
    run c s (.more e rest) = .error f := by
  rw [run,(StrategyEvent.failed ..).mpr bad]

-- spec: logic.strategy.run logic.strategy.steps
def fallback (q : Unit → Program P) : Program P → Program P
  | .done (some p) => .done (some p)
  | .done none => q ()
  | .more e next => .more e (fun _ => fallback q (next ()))

-- spec: logic.strategy.run logic.strategy.steps
def orElse (p : Program P) (q : Unit → Program P) : Program P :=
  .more .evaluate (fun _ => fallback q p)

-- spec: logic.strategy.run logic.strategy.steps
theorem selection (p : Program P) (q : Unit → Program P) :
    answer (orElse p q) = match answer p with | some r => some r | none => answer (q ()) := by
  rw [orElse,answer]
  induction p with
  | done r => cases r <;> rfl
  | more _ _ ih => exact ih ()

-- spec: logic.strategy.run logic.strategy.steps
theorem demanded (p : Program P) (q : Unit → Program P) :
    events (orElse p q) = Event.evaluate :: (events p ++
      match answer p with | some _ => [] | none => events (q ())) := by
  rw [orElse,events,List.cons.injEq]
  refine ⟨rfl,?_⟩
  induction p with
  | done r => cases r <;> rfl
  | more e next ih => simp only [events,fallback,answer,List.cons_append,ih ()]

-- spec: logic.strategy.run logic.strategy.steps
theorem fallback_run (c : Compiler) (s : State) (p : Program P) (q : Unit → Program P) :
    run c s (fallback q p) =
      match run c s p with
      | .ok ⟨u,none⟩ => run c u (q ())
      | result => result := by
  induction p generalizing s with
  | done r => cases r <;> rfl
  | more e next ih =>
    rw [fallback,run,run]
    cases advance c s e with
    | error => rfl
    | ok u => exact ih () u

-- spec: logic.strategy.run logic.strategy.steps
theorem short (c : Compiler) (s u : State) (p : Program P) (q : Unit → Program P)
    (charge : advance c s .evaluate = .ok u)
    (out : Except Fault (Receipt P)) (first : run c u p = out)
    (stop : ∀ v, out ≠ .ok ⟨v,none⟩) : run c s (orElse p q) = out := by
  rw [orElse,run,charge]
  dsimp only
  rw [fallback_run,first]
  cases out with
  | error => rfl
  | ok r =>
    rcases r with ⟨v,_|a⟩
    · exact False.elim (stop v rfl)
    · rfl

-- spec: logic.strategy.run logic.strategy.steps
theorem retry (c : Compiler) (s u v : State) (p : Program P) (q : Unit → Program P)
    (charge : advance c s .evaluate = .ok u)
    (first : run c u p = .ok ⟨v,none⟩) : run c s (orElse p q) = run c v (q ()) := by
  rw [orElse,run,charge]
  dsimp only
  rw [fallback_run,first]

end Reference.Validity.StrategyDemand
