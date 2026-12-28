import Reference.Validity.ScopeTupleCall

/-! The built-in methods have no Core body. A recursive expansion nests each checked component around the tail. Direct elaboration checks the two actual linear lists. Both must agree on the complete sequence including places, callee substitutions, evidence, and operands. -/
namespace Reference.Validity.ScopeTupleExpand
open ScopeTupleCall

-- spec: gen.scope.tuple core.check.enter.tuple
structure Code where
  before : List (SepPath.Place × EntryOpen.Input)
  after : List (SepPath.Place × EntryClose.Call)

variable (ctx : Context)

-- spec: gen.scope.tuple core.check.enter.tuple
def start (s : Slot) := (place ctx s,s.2.input)
-- spec: gen.scope.tuple core.check.enter.tuple
def stop (s : Slot) := (place ctx s,s.2.stop)

-- spec: gen.scope.tuple core.check.enter.tuple
def emit (xs : List Slot) : Code := ⟨xs.map (start ctx),xs.reverse.map (stop ctx)⟩

-- spec: gen.scope.tuple core.check.enter.tuple
inductive Expansion : List Slot → Code → Prop where
  | nil : Expansion [] ⟨[],[]⟩
  | cons : Opens ctx x → Expansion xs code → Closes ctx x →
      Expansion (x :: xs) ⟨start ctx x :: code.before,code.after ++ [stop ctx x]⟩

-- spec: gen.scope.tuple core.check.enter.tuple
def Legal (xs : List Slot) := ∀ s ∈ xs, Opens ctx s ∧ Closes ctx s

-- spec: gen.scope.tuple core.check.enter.tuple
theorem canonical (h : Expansion ctx xs code) : Legal ctx xs ∧ emit ctx xs = code := by
  induction h with
  | nil => exact ⟨(fun _ m => by cases m),rfl⟩
  | cons a _ b ih =>
    obtain ⟨ok,rfl⟩ := ih
    exact ⟨List.forall_mem_cons.mpr ⟨⟨a,b⟩,ok⟩,by simp [emit]⟩

-- spec: gen.scope.tuple core.check.enter.tuple
theorem expand (h : Legal ctx xs) : Expansion ctx xs (emit ctx xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨⟨a,b⟩,tail⟩ := List.forall_mem_cons.mp h
    simpa [emit] using Expansion.cons a (ih tail) b

-- spec: gen.scope.tuple core.check.enter.tuple
def calls (f : Slot → Except Unit Unit) : List Slot → Except Unit Unit
  | [] => .ok ()
  | x :: xs => do
    let _ ← f x
    calls f xs

-- spec: gen.scope.tuple core.check.enter.tuple
theorem all_calls (f : Slot → Except Unit Unit) (P : Slot → Prop)
    (ok : ∀ s u, f s = .ok u ↔ P s) (xs : List Slot) (u : Unit) :
    calls f xs = .ok u ↔ ∀ s ∈ xs, P s := by
  cases u
  induction xs with
  | nil => simp [calls]
  | cons x xs ih => simp [calls,bind_ok,ok,ih]

-- spec: gen.scope.tuple core.check.enter.tuple
def direct (xs : List Slot) : Except Unit Code := do
  let _ ← calls (beginCall ctx) xs
  let _ ← calls (endCall ctx) xs.reverse
  return emit ctx xs

-- spec: gen.scope.tuple core.check.enter.tuple
theorem equivalent (xs : List Slot) (c : Code) :
    direct ctx xs = .ok c ↔ Expansion ctx xs c := by
  simp only [direct,bind_ok,all_calls _ _ (opened ctx),all_calls _ _ (closed ctx),
    List.mem_reverse,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨_,v,_,w,rfl⟩
    exact expand _ (fun s m => ⟨v s m,w s m⟩)
  · intro h
    obtain ⟨all,out⟩ := canonical _ h
    exact ⟨(),fun s m => (all s m).1,(),fun s m => (all s m).2,out⟩

-- spec: gen.scope.tuple core.check.enter.tuple
def stage := Stage.ofDecision (direct ctx) (Expansion ctx) (equivalent ctx)

-- spec: gen.scope.tuple core.check.enter.tuple
theorem order {i : Nat} (h : Expansion ctx xs c) (m : xs[i]? = some s) :
    c.before[i]? = some (place ctx s,s.2.input) ∧
    c.after.reverse[i]? = some (place ctx s,s.2.stop) := by
  rw [← (canonical _ h).2]
  simp [emit,← List.map_reverse,m,start,stop]

end Reference.Validity.ScopeTupleExpand
