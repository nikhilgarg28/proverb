import Reference.Validity.StrategyBody
import Reference.Validity.StrategyGoal

/-! Events are demands of the logical evaluator. A built-in reports
term visits and search units. A finishing attempt carries the whole
goal it saw, including the facts. A single compiler chooses the meter
and limit. Charge any extra deterministic work in addition to the
unit step and the reported work. -/
namespace Reference.Validity.StrategyEvent
open StrategyBody StrategyGoal

-- spec: logic.strategy.run
inductive Finisher where
  | check | compute | linear | search

-- spec: logic.strategy.run
structure Work where
  visits : Nat
  search : Nat

-- spec: logic.strategy.run logic.strategy.crate
inductive Event where
  | evaluate
  | demand (variableId : Nat)
  | call (key : Key)
  | builtin (work : Work) (attempt : Option (Finisher × Goal))

-- spec: logic.strategy.run
structure Meter where
  limit : Nat
  extra : Work → Nat

-- spec: logic.strategy.run
def units (m : Meter) : Event → Nat
  | .builtin w _ => (w.visits + w.search + m.extra w) + 1
  | _ => 1

-- spec: logic.strategy.run
def weight : Event → Nat
  | .builtin w _ => (w.visits + w.search) + 1
  | _ => 1

-- spec: logic.strategy.run
theorem covers (m : Meter) (e : Event) : 0 < weight e ∧ weight e ≤ units m e := by
  cases e with
  | builtin => exact ⟨Nat.succ_pos _,Nat.succ_le_succ (Nat.le_add_right ..)⟩
  | _ => exact ⟨Nat.succ_pos _,Nat.le_refl _⟩

-- spec: logic.strategy.run logic.strategy.crate
structure State where
  remaining : Nat
  last : Goal
  context : Context

-- spec: logic.strategy.run logic.strategy.crate
structure Compiler where
  meter : Meter
  catalog : Catalog

-- spec: logic.strategy.run logic.strategy.crate
def start (c : Compiler) (g : Goal) (p : Permissions) : State :=
  ⟨c.meter.limit,g,⟨p,[]⟩⟩

-- spec: logic.strategy.run logic.strategy.crate
inductive Fault where
  | limit (cap : Nat)
  | unknown (variableId : Nat)
  | access (reason : StrategyBody.Error)

-- spec: logic.strategy.run
def latest (old : Goal) : Event → Goal
  | .builtin _ (some (_,g)) => g
  | _ => old

-- spec: logic.strategy.run logic.strategy.crate
def advance (c : Compiler) (s : State) (e : Event) : Except Fault State :=
  if units c.meter e ≤ s.remaining then
    let u := {s with remaining := s.remaining - units c.meter e, last := latest s.last e}
    match e with
    | .demand x => .error (.unknown x)
    | .call k =>
      match fetch c.catalog k with
      | .error reason => .error (.access reason)
      | .ok a => .ok {u with context := record s.context k a}
    | _ => .ok u
  else .error (.limit c.meter.limit)

-- spec: logic.strategy.run logic.strategy.crate
def Effect (c : Compiler) (x : Context) (e : Event) (y : Context) : Prop :=
  match e with
  | .demand _ => False
  | .call k => ∃ a, StrategyBody.Valid c.catalog k a ∧ record x k a = y
  | _ => x = y

-- spec: logic.strategy.run logic.strategy.crate
def Valid (c : Compiler) (s : State) (e : Event) (out : State) : Prop :=
  s.remaining = out.remaining + units c.meter e ∧
  latest s.last e = out.last ∧ Effect c s.context e out.context

-- spec: logic.strategy.run logic.strategy.crate
def Rejects (c : Compiler) (s : State) (e : Event) : Fault → Prop
  | .limit cap => cap = c.meter.limit ∧ s.remaining < units c.meter e
  | .unknown x => units c.meter e ≤ s.remaining ∧ e = .demand x
  | .access reason => units c.meter e ≤ s.remaining ∧
    ∃ k, e = .call k ∧ StrategyBody.Rejects c.catalog k reason

-- spec: logic.strategy.run
theorem paid (n cost left : Nat) : (cost ≤ n ∧ n - cost = left) ↔ n = left + cost := by
  constructor
  · rintro ⟨h,rfl⟩; exact (Nat.sub_add_cancel h).symm
  · rintro rfl; exact ⟨Nat.le_add_left ..,Nat.add_sub_cancel ..⟩

-- spec: logic.strategy.run logic.strategy.crate
theorem advanced (c : Compiler) (s : State) (e : Event) (out : State) :
    advance c s e = .ok out ↔ Valid c s e out := by
  cases out
  simp only [Valid,← paid]
  by_cases h : units c.meter e ≤ s.remaining
  · cases e with
    | call k =>
      cases eq : fetch c.catalog k <;> simp [advance,Effect,h,← fetched,eq]
    | _ => simp [advance,Effect,h]
  · simp [advance,h]

-- spec: logic.strategy.run logic.strategy.crate
theorem failed (c : Compiler) (s : State) (e : Event) (f : Fault) :
    advance c s e = .error f ↔ Rejects c s e f := by
  by_cases h : units c.meter e ≤ s.remaining
  · cases e with
    | call k =>
      cases eq : fetch c.catalog k <;> cases f <;>
        simp [advance,Rejects,h,Nat.not_lt.mpr h,← denied,eq]
    | _ => cases f <;> simp [advance,Rejects,h,Nat.not_lt.mpr h]
  · cases f <;> simp [advance,Rejects,h,Nat.lt_of_not_ge h,eq_comm]

-- spec: logic.strategy.run logic.strategy.crate
def stage (c : Compiler) (s : State) : Stage Event State Fault :=
  ⟨Valid c s,Rejects c s,advance c s,advanced c s,failed c s⟩

end Reference.Validity.StrategyEvent
