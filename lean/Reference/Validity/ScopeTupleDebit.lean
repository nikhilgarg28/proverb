import Reference.Validity.ScopeTupleProgram

/-! Ownership across the reverse list of calls. Each resolved by-value source has a current binding identity. A copy can pay again. A move spends that binding, even if two components use the very same permission type. A replacement binding has its own identity. -/
namespace Reference.Validity.ScopeTupleDebit
open EntryValue ScopeTupleCall

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
abbrev Store := Nat → Option Nat

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def erase (s : Store) (n : Nat) : Store := fun i => if i = n then none else s i

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
inductive Debit (s : Store) : Operand → Store → Prop where
  | move : s n = some t → Debit s ⟨some ⟨t,n⟩,.move⟩ (erase s n)
  | copy : s n = some t → Debit s ⟨some ⟨t,n⟩,.copy⟩ s

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def charge (s : Store) : Operand → Except Unit Store
  | ⟨some t,.move⟩ => if s t.identity = some t.type then .ok (erase s t.identity) else .error ()
  | ⟨some t,.copy⟩ => if s t.identity = some t.type then .ok s else .error ()
  | _ => .error ()

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem charged (s : Store) (op : Operand) (out : Store) : charge s op = .ok out ↔ Debit s op out := by
  constructor
  · rcases op with ⟨_|⟨t,n⟩,_|_|_⟩ <;> simp only [charge,guard_success,Except.ok.injEq]
    all_goals try solve | intro h; cases h
    · rintro ⟨h,rfl⟩; exact .move h
    · rintro ⟨h,rfl⟩; exact .copy h
  · intro h; cases h <;> simp [charge, *]

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
inductive Pays : Store → List Operand → Store → Prop where
  | nil : Pays s [] s
  | cons : Debit s o q → Pays q ops out → Pays s (o :: ops) out

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def pay (s : Store) : List Operand → Except Unit Store
  | [] => .ok s
  | o :: ops => do pay (← charge s o) ops

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem paid (s : Store) (ops : List Operand) (out : Store) : pay s ops = .ok out ↔ Pays s ops out := by
  induction ops generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons x xs ih =>
    rw [pay,bind_ok]
    constructor
    · rintro ⟨_,h,g⟩; exact .cons ((charged ..).mp h) ((ih _).mp g)
    · intro h; cases h with
      | cons a b => exact ⟨_,(charged ..).mpr a,(ih _).mpr b⟩

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def stage (s : Store) := Stage.ofDecision (pay s) (Pays s) (paid s)

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem unchanged (ok : Pays s ops out) (n : Nat) (absent : s n = none) :
    out n = none := by
  induction ok with
  | nil => exact absent
  | cons a _ ih =>
    apply ih
    cases a with
    | move => simp [erase,absent]
    | copy => exact absent

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem exhausted (ok : Pays s ops out) (use : Operand.mk (some ⟨t,n⟩) .move ∈ ops) :
    out n = none := by
  induction ok with
  | nil => cases use
  | cons a tail ih =>
    rcases List.mem_cons.mp use with eq|m
    · cases eq; cases a; exact unchanged tail _ (by simp [erase])
    · exact ih m

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem once (ok : Pays s ops out) (use : Operand.mk (some ⟨t,n⟩) kind ∈ ops) :
    s n = some t := by
  induction ok with
  | nil => cases use
  | cons a tail ih =>
    rcases List.mem_cons.mp use with eq|m
    · cases eq; cases a <;> assumption
    · have pre := ih m
      cases a with
      | move => unfold erase at pre; split at pre <;> first | exact pre | cases pre
      | copy => exact pre

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem no_reuse (ok : Pays s (⟨some ⟨t,n⟩,.move⟩ :: ops) out) :
    ∀ u k, Operand.mk (some ⟨u,n⟩) k ∉ ops := by
  cases ok with
  | cons a tail =>
    cases a
    intro u k m
    have bad := once tail m
    simp [erase] at bad

end Reference.Validity.ScopeTupleDebit
