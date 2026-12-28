import Reference.Validity.YieldPass

/-! Trace of completed writes to a result slot. Reads and
operations on disjoint slots have no write event here. Each
event carries the new observation of the whole slot, including
any updates to subplaces. -/
namespace Reference.Validity.YieldWrites
open YieldBase YieldPass

variable {A : Type}

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
inductive Changes : Live A → List Nat → Live A → Prop where
  | nil : Changes u [] u
  | write : u.mode = .exclusive → Changes {u with current := n} ns w →
      Changes u (n :: ns) w

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
def run (u : Live A) : List Nat → Except Unit (Live A)
  | [] => .ok u
  | n :: ns => if u.mode = .exclusive then run {u with current := n} ns else .error ()

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem executed (u : Live A) (xs : List Nat) (w : Live A) :
    run u xs = .ok w ↔ Changes u xs w := by
  constructor
  · induction xs generalizing u with
    | nil => intro h; cases h; exact .nil
    | cons n ns ih =>
      rw [run]; split
      · exact fun h => .write (by assumption) (ih _ h)
      · intro h; cases h
  · intro h
    induction h with
    | nil => rfl
    | write e _ ih => rw [run,ite_eq_left e]; exact ih

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
def stage (xs : List Nat) (A : Type) :=
  Stage.ofDecision (fun u : Live A => run u xs) (fun u => Changes u xs)
    (fun u w => executed u xs w)

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem retained {u w : Live A} (h : Changes u ns w) :
    w.entry = u.entry ∧ w.mode = u.mode := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | write _ _ ih => exact ih

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem shared {u w : Live A} (h : Changes u ns w) (read : u.mode = .shared) :
    ns = [] ∧ w = u := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | write eq _ => rw [read] at eq; cases eq

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem append (u : Live A) (xs ys : List Nat) :
    run u (xs ++ ys) = (run u xs >>= fun v => run v ys) := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,run]
    split
    · exact ih _
    · rfl

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem final_write {u : Live A} (ok : u.mode = .exclusive) (xs : List Nat) (last : Nat) :
    (stage (xs ++ [last]) A).check u = .ok {u with current := last} := by
  rw [Stage.accepts]
  induction xs generalizing u with
  | nil => exact .write ok .nil
  | cons x xs ih => exact .write ok (ih ok)

end Reference.Validity.YieldWrites
