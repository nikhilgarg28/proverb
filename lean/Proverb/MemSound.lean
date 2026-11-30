/-
A soundness theorem for a small language: straight-line programs of memory
operations.

The checker tracks, for each pointer allocated so far, which permission
exists for it. The theorem: a program this checker accepts never reaches a
stuck state when its operations are run by the interpreter's primitives.

This is the shape the proof for the whole core must take. The checker's
state is related to the machine state by an invariant (heap agreement), each
accepted step preserves it, and the invariant rules out stuck states.
-/
import Proverb.Memory

namespace Proverb

/-- An operation on the `p`-th pointer allocated. -/
inductive MemOp where
  | alloc
  | init (p : Nat) (v : Int)
  | read (p : Nat)
  | take (p : Nat)
  | free (p : Nat)
  deriving Repr

/-- The checker's state: the permission held for each pointer, if any. -/
abbrev PermState := List (Option PK)

def permsOf (st : PermState) : Perms := fun b => (st[b]?).join

theorem permsOf_set (st : PermState) (p : Nat) (x : Option PK) (h : p < st.length) :
    permsOf (st.set p x) = (permsOf st).set p x := by
  funext b
  by_cases e : b = p
  · subst e; simp [permsOf, Perms.set, h]
  · have : p ≠ b := fun x => e x.symm
    simp [permsOf, Perms.set, e, this]

theorem permsOf_push (st : PermState) (x : Option PK) :
    permsOf (st ++ [x]) = (permsOf st).set st.length x := by
  funext b
  by_cases e : b = st.length
  · subst e; simp [permsOf, Perms.set]
  · by_cases l : b < st.length
    · simp [permsOf, Perms.set, e, List.getElem?_append, l]
    · have g : st.length < b := by omega
      simp [permsOf, Perms.set, e, List.getElem?_append, l]
      have : ¬ (b - st.length = 0) := by omega
      simp [this]

/-- One step of the checker: the permission each operation needs and gives. -/
def MemOp.check (st : PermState) : MemOp → Option PermState
  | .alloc => some (st ++ [some .uninit])
  | .init p _ => if st[p]? = some (some .uninit) then some (st.set p (some .pointsTo)) else none
  | .read p => if st[p]? = some (some .pointsTo) then some st else none
  | .take p => if st[p]? = some (some .pointsTo) then some (st.set p (some .uninit)) else none
  | .free p => if st[p]? = some (some .uninit) then some (st.set p none) else none

/-- One step of the machine, by the interpreter's own primitives. The `p`-th
pointer is block `p`, since blocks are numbered in order of allocation. -/
def MemOp.run (m : MState) : MemOp → Run MState
  | .alloc => (callTrusted "alloc" [] m).map (·.2)
  | .init p v => (callTrusted "init" [.ptr p, .int v] m).map (·.2)
  | .read p => (callTrusted "read" [.ptr p] m).map (·.2)
  | .take p => (callTrusted "take" [.ptr p] m).map (·.2)
  | .free p => (callTrusted "free" [.ptr p] m).map (·.2)

/-- The invariant relating the checker's state to the machine's. -/
def Rel (st : PermState) (m : MState) : Prop :=
  Agree m.heap (permsOf st) ∧ m.heap.size = st.length

theorem get_lt {st : PermState} {p : Nat} {x : Option PK} (h : st[p]? = some x) : p < st.length := by
  have : (st[p]?).isSome := by simp [h]
  simpa using this

theorem permsOf_get {st : PermState} {p : Nat} {k : PK} (h : st[p]? = some (some k)) :
    permsOf st p = some k := by simp [permsOf, h]

/-- An accepted step is not stuck and preserves the invariant. -/
theorem MemOp.step_sound {st st' : PermState} {m : MState} {op : MemOp}
    (r : Rel st m) (c : op.check st = some st') :
    ∃ m', op.run m = .ok m' ∧ Rel st' m' := by
  obtain ⟨ag, sz⟩ := r
  cases op with
  | alloc =>
      simp only [MemOp.check, Option.some.injEq] at c
      subst c
      obtain ⟨m', e, ag', sz'⟩ := alloc_ok m _ ag
      refine ⟨m', by simp [MemOp.run, e, Except.map], ?_, by simp [sz', sz]⟩
      rw [permsOf_push, ← sz]; exact ag'
  | init p v =>
      simp only [MemOp.check] at c
      split at c
      · rename_i h
        simp only [Option.some.injEq] at c
        subst c
        obtain ⟨m', e, ag', sz'⟩ := init_ok m _ ag p (.int v) (permsOf_get h) (by simp [Val.isEmpty])
        refine ⟨m', by simp [MemOp.run, e, Except.map], ?_, by simp [sz', sz]⟩
        rw [permsOf_set _ _ _ (get_lt h)]; exact ag'
      · cases c
  | read p =>
      simp only [MemOp.check] at c
      split at c
      · rename_i h
        simp only [Option.some.injEq] at c
        subst c
        obtain ⟨v, e, _⟩ := read_ok m _ ag p (permsOf_get h)
        exact ⟨m, by simp [MemOp.run, e, Except.map], ag, sz⟩
      · cases c
  | take p =>
      simp only [MemOp.check] at c
      split at c
      · rename_i h
        simp only [Option.some.injEq] at c
        subst c
        obtain ⟨v, m', e, ag', sz'⟩ := take_ok m _ ag p (permsOf_get h)
        refine ⟨m', by simp [MemOp.run, e, Except.map], ?_, by simp [sz', sz]⟩
        rw [permsOf_set _ _ _ (get_lt h)]; exact ag'
      · cases c
  | free p =>
      simp only [MemOp.check] at c
      split at c
      · rename_i h
        simp only [Option.some.injEq] at c
        subst c
        obtain ⟨m', e, ag', sz'⟩ := free_ok m _ ag p (permsOf_get h)
        refine ⟨m', by simp [MemOp.run, e, Except.map], ?_, by simp [sz', sz]⟩
        rw [permsOf_set _ _ _ (get_lt h)]; exact ag'
      · cases c

def checkOps : PermState → List MemOp → Option PermState
  | st, [] => some st
  | st, op :: ops =>
      match op.check st with
      | some st' => checkOps st' ops
      | none => none

def runOps : MState → List MemOp → Run MState
  | m, [] => .ok m
  | m, op :: ops =>
      match op.run m with
      | .ok m' => runOps m' ops
      | .error e => .error e

theorem ops_sound {ops : List MemOp} : ∀ {st st' : PermState} {m : MState},
    Rel st m → checkOps st ops = some st' → ∃ m', runOps m ops = .ok m' ∧ Rel st' m' := by
  induction ops with
  | nil =>
      intro st st' m r c
      simp only [checkOps, Option.some.injEq] at c
      subst c
      exact ⟨m, rfl, r⟩
  | cons op ops ih =>
      intro st st' m r c
      simp only [checkOps] at c
      split at c
      · rename_i st1 h1
        obtain ⟨m1, e1, r1⟩ := MemOp.step_sound r h1
        obtain ⟨m2, e2, r2⟩ := ih r1 c
        exact ⟨m2, by simp [runOps, e1, e2], r2⟩
      · cases c

/-- **Soundness for memory programs.** A program the checker accepts, run
from the empty heap, is never stuck: every operation succeeds. In
particular it never reads or writes a freed block, never reads an empty
cell, and never frees a block twice. -/
theorem mem_sound (ops : List MemOp) (st' : PermState) (c : checkOps [] ops = some st') :
    ∃ m', runOps {} ops = .ok m' := by
  have r0 : Rel [] ({} : MState) := ⟨by intro b k hb; simp [permsOf] at hb, rfl⟩
  obtain ⟨m', e, _⟩ := ops_sound r0 c
  exact ⟨m', e⟩

/-- If, in addition, no permission is left at the end, every block the
program allocated has been freed: nothing leaks. -/
theorem mem_no_leak (ops : List MemOp) (st' : PermState) (c : checkOps [] ops = some st')
    (done : ∀ p : Nat, (st'[p]?).join = none) :
    ∃ m', runOps {} ops = .ok m' ∧ ∀ b k, permsOf st' b ≠ some k := by
  obtain ⟨m', e⟩ := mem_sound ops st' c
  exact ⟨m', e, fun b k h => by simp [permsOf, done b] at h⟩

end Proverb
