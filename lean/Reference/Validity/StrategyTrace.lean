import Reference.Validity.StrategyEvent

/-! A completed prefix and a single offending event justify a failed
run. Nothing about the suffix can justify a fault at an earlier event. -/
namespace Reference.Validity.StrategyTrace
open StrategyEvent StrategyBody StrategyGoal

-- spec: logic.strategy.run logic.strategy.crate
inductive Path (c : Compiler) : State → List Event → State → Prop where
  | nil : Path c s [] s
  | step : StrategyEvent.Valid c s e u → Path c u es v → Path c s (e :: es) v

-- spec: logic.strategy.run logic.strategy.crate
def Stops (c : Compiler) (s : State) (es : List Event) (err : Fault) : Prop :=
  ∃ pre e rest u, es = pre ++ e :: rest ∧ Path c s pre u ∧ StrategyEvent.Rejects c u e err

-- spec: logic.strategy.run logic.strategy.crate
def audit (c : Compiler) (s : State) : List Event → Except Fault State
  | [] => .ok s
  | e :: es =>
    match advance c s e with
    | .error f => .error f
    | .ok u => audit c u es

-- spec: logic.strategy.run logic.strategy.crate
theorem audited (c : Compiler) (s : State) (es : List Event) (out : State) :
    audit c s es = .ok out ↔ Path c s es out := by
  constructor
  · induction es generalizing s with
    | nil => intro eq; cases Except.ok.inj eq; exact .nil
    | cons e es ih =>
      rw [audit]
      split
      · intro bad; contradiction
      · exact fun yes => .step ((advanced ..).mp ‹_›) (ih _ yes)
  · intro h
    induction h with
    | nil => rfl
    | step ok _ ih => rw [audit,(advanced ..).mpr ok]; exact ih

-- spec: logic.strategy.run logic.strategy.crate
theorem resume (c : Compiler) (s : State) (es : List Event) (out : State)
    (path : Path c s es out) (more : List Event) :
    audit c s (es ++ more) = audit c out more := by
  induction path with
  | nil => rfl
  | step ok _ ih => rw [List.cons_append,audit,(advanced ..).mpr ok]; exact ih

-- spec: logic.strategy.run logic.strategy.crate
theorem stopped (c : Compiler) (s : State) (es : List Event) (err : Fault) :
    audit c s es = .error err ↔ Stops c s es err := by
  constructor
  · induction es generalizing s with
    | nil => intro bad; contradiction
    | cons e es ih =>
      rw [audit]
      cases hit : advance c s e with
      | error f =>
        intro eq
        cases Except.error.inj eq
        exact ⟨[],e,es,s,rfl,.nil,(failed ..).mp hit⟩
      | ok u =>
        intro yes
        obtain ⟨pre,bad,rest,v,rfl,path,no⟩ := ih u yes
        exact ⟨e :: pre,bad,rest,v,rfl,.step ((advanced ..).mp hit) path,no⟩
  · rintro ⟨pre,e,rest,u,rfl,path,no⟩
    rw [resume _ _ _ _ path,audit,(failed ..).mpr no]

-- spec: logic.strategy.run logic.strategy.crate
def stage (c : Compiler) (s : State) : Stage (List Event) State Fault :=
  ⟨Path c s,Stops c s,audit c s,audited c s,stopped c s⟩

-- spec: logic.strategy.run
theorem budget (c : Compiler) (s : State) (es : List Event) (out : State)
    (path : Path c s es out) :
    s.remaining = out.remaining + (es.map (units c.meter)).sum := by
  induction path with
  | nil => rfl
  | step ok _ ih =>
    rw [ok.1,ih,List.map_cons,List.sum_cons,Nat.add_assoc,Nat.add_comm _ (units _ _)]

-- spec: logic.strategy.run
theorem bounded (c : Compiler) (s : State) (es : List Event) (out : State)
    (path : Path c s es out) :
    es.length ≤ (es.map weight).sum ∧ (es.map weight).sum ≤ s.remaining := by
  induction path with
  | nil => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | @step s e u es v ok _ ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,ok.1,Nat.add_comm u.remaining,Nat.add_comm es.length]
    exact ⟨Nat.add_le_add (covers c.meter e).1 ih.1,Nat.add_le_add (covers c.meter e).2 ih.2⟩

-- spec: logic.strategy.run
theorem overflow (c : Compiler) (s : State) (es : List Event) (cap : Nat)
    (no : Stops c s es (.limit cap)) :
    cap = c.meter.limit ∧ ∃ pre e rest, es = pre ++ e :: rest ∧
      (pre.map (units c.meter)).sum ≤ s.remaining ∧
      s.remaining < (pre.map (units c.meter)).sum + units c.meter e := by
  obtain ⟨pre,e,rest,u,rfl,path,eq,lt⟩ := no
  refine ⟨eq,pre,e,rest,rfl,?_⟩
  rw [budget _ _ _ _ path,Nat.add_comm u.remaining]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩

-- spec: logic.strategy.run
theorem last (c : Compiler) (s : State) (es : List Event) (out : State)
    (path : Path c s es out) : out.last = es.foldl latest s.last := by
  induction path with
  | nil => rfl
  | step ok _ ih => rw [List.foldl_cons,ok.2.1,ih]

-- spec: logic.strategy.run logic.strategy.crate
theorem permissions (c : Compiler) (s : State) (es : List Event) (out : State)
    (path : Path c s es out) : out.context.permissions = s.context.permissions := by
  induction path with
  | nil => rfl
  | @step s e u _ _ ok _ ih =>
    rw [ih]
    have h := ok.2.2
    cases e with
    | call k =>
      obtain ⟨a,_,eq⟩ := h
      rw [← eq,unchanged]
    | demand => contradiction
    | _ => exact congrArg Context.permissions (Eq.symm h)

end Reference.Validity.StrategyTrace
