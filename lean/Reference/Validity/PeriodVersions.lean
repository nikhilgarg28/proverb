import Reference.Validity.PeriodContract

/-! The contents tracked by Core are symbolic variables. The input supplies the first unused index and the number of fresh binders allocated between enter and exit. An exclusive enter has a final value of its own, even when the body allocates no binders. An exit publishes a separate variable at release. -/
namespace Reference.Validity.PeriodVersions
open YieldBase

-- spec: ops.using.exclusive core.check.enter.exclusive
structure Input where
  old : Nat
  next : Nat
  inside : Nat

-- spec: ops.using.exclusive core.check.enter.exclusive
structure Result where
  entryFinal : Nat
  exitFinal : Nat
  next : Nat

-- spec: ops.using.exclusive core.check.enter.exclusive
inductive Effects : Loan → Input → Result → Prop where
  | read : old < n → Effects .shared ⟨old,n,k⟩ ⟨old,old,n+k⟩
  | change : old < n → Effects .exclusive ⟨old,n,k⟩ ⟨n,n+1+k,n+1+k+1⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
def update (m : Loan) (i : Input) : Except Unit Result :=
  if i.old < i.next then
    match m with
    | .shared => .ok ⟨i.old,i.old,i.next+i.inside⟩
    | .exclusive =>
      let last := i.next+1+i.inside
      .ok ⟨i.next,last,last+1⟩
  else .error ()

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem updated (m : Loan) (i : Input) (r : Result) :
    update m i = .ok r ↔ Effects m i r := by
  constructor
  · rcases i with ⟨v,n,k⟩
    unfold update
    rw [guard_success]
    rintro ⟨h,e⟩
    cases m <;> cases e <;> constructor <;> exact h
  · intro h; cases h <;> simp [update, *]

-- spec: ops.using.exclusive core.check.enter.exclusive
def stage (m : Loan) := Stage.ofDecision (update m) (Effects m) (updated m)

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem fresh (h : Effects .exclusive i r) :
    i.old < r.entryFinal ∧ r.entryFinal = i.next ∧
    r.entryFinal + i.inside < r.exitFinal ∧ r.exitFinal < r.next := by
  cases h with
  | change bound =>
    exact ⟨bound,rfl,by simp [Nat.add_right_comm],Nat.lt_succ_self _⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem no_reuse (h : Effects .exclusive i r) (v : Nat) (known : v < i.next) :
    v ≠ r.entryFinal ∧ v ≠ r.exitFinal ∧ r.entryFinal ≠ r.exitFinal := by
  obtain ⟨_,eq,gap,_⟩ := fresh h
  have first : v < r.entryFinal := eq.symm ▸ known
  have last := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) gap
  exact ⟨Nat.ne_of_lt first,Nat.ne_of_lt (Nat.lt_trans first last),Nat.ne_of_lt last⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem forget (h : Effects .exclusive i r) (before after : V) :
    ∃ values : Nat → V, values i.old = before ∧ values r.exitFinal = after := by
  have old : i.old < i.next := (fresh h).2.1 ▸ (fresh h).1
  exact ⟨fun n => if n = r.exitFinal then after else before,
    ite_eq_right (no_reuse h _ old).2.1,ite_eq_left rfl⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem retains (h : Effects .shared i r) :
    r.entryFinal = i.old ∧ r.exitFinal = i.old := by
  cases h; exact ⟨rfl,rfl⟩

end Reference.Validity.PeriodVersions
