import Reference.Validity.RunIsolation

/-! The two depth(64) examples differ only in the order of the
alternatives. The proof uses a lower bound for every depth, without
constructing the exponential trace. -/
namespace Reference.Validity.RunDepth
open StrategyEvent StrategyTrace StrategyDemand

-- spec: logic.strategy.run logic.strategy.steps
def again : Nat → Program Nat
  | 0 => .more .evaluate (fun _ => .done none)
  | n+1 => StrategyDemand.orElse (again n) (fun _ => again n)

-- spec: logic.strategy.run logic.strategy.steps
theorem empty (n : Nat) : answer (again n) = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [again,selection,ih]

-- spec: logic.strategy.run logic.strategy.steps
theorem twice (n : Nat) : events (again (n+1)) =
    .evaluate :: (events (again n) ++ events (again n)) := by
  rw [again,demanded,empty]

-- spec: logic.strategy.run
theorem size (n : Nat) : 2^n ≤ (events (again n)).length := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [twice,List.length_cons,List.length_append,Nat.pow_succ,Nat.mul_two]
    exact Nat.le_succ_of_le (Nat.add_le_add ih ih)

-- spec: logic.strategy.run
theorem only (n : Nat) (e : Event) (mem : e ∈ events (again n)) : e = .evaluate := by
  induction n with
  | zero => simpa [again,events] using mem
  | succ n ih =>
    rw [twice] at mem
    rcases List.mem_cons.mp mem with hit|old
    · exact hit
    · exact ih ((List.mem_append.mp old).elim id id)

-- spec: logic.strategy.run
theorem stopped (c : Compiler) (s : State) (n : Nat) (small : s.remaining < 2^n) :
    run c s (again n) = .error (.limit c.meter.limit) := by
  cases eq : run c s (again n) with
  | ok r =>
    obtain ⟨count,cost⟩ := finite _ _ _ _ eq
    exact False.elim (Nat.not_le_of_lt small (Nat.le_trans (size n) (Nat.le_trans count cost)))
  | error reason =>
    obtain ⟨pre,e,rest,u,steps,_,_,no⟩ := RunIsolation.rejected_work _ _ _ _ eq
    have hit := only n e (by rw [steps]; exact List.mem_append_right _ (.head _))
    subst e
    cases reason with
    | limit k => rw [no.1]
    | unknown => cases no.2
    | access => obtain ⟨_,_,eq',_⟩ := no; contradiction

-- spec: logic.strategy.run logic.strategy.steps
theorem too_many (c : Compiler) (s : State) (q : Unit → Program Nat) (small : s.remaining < 2^64) :
    run c s (StrategyDemand.orElse (again 64) q) = .error (.limit c.meter.limit) := by
  cases hit : advance c s .evaluate with
  | error f =>
    have no := (StrategyEvent.failed ..).mp hit
    cases f with
    | limit k => rw [StrategyDemand.orElse,run,hit,no.1]
    | unknown => cases no.2
    | access => obtain ⟨_,_,eq',_⟩ := no; contradiction
  | ok u =>
    have enough : u.remaining < 2^64 := by
      rw [((advanced ..).mp hit).1] at small
      exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) small
    exact short c s u _ q hit _ (stopped _ _ _ enough) (by simp)

-- spec: logic.strategy.run logic.strategy.steps
theorem not_needed (c : Compiler) (s u v : State) (p : Program Nat) (proof : Nat)
    (charge : advance c s .evaluate = .ok u) (success : run c u p = .ok ⟨v,some proof⟩) :
    run c s (StrategyDemand.orElse p (fun _ => again 64)) = .ok ⟨v,some proof⟩ := by
  exact short c s u _ _ charge _ success (by intro a eq; cases Except.ok.inj eq)

end Reference.Validity.RunDepth
