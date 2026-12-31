/-
Trial: a lock whose word and value are cells of one struct,

    struct Mutex<T> { value: Cell<T>, word: Atomic<u32, LockOf<value.name>> }

What lies at the word is the whole right to the value's cell while the word
says "free", and nothing while it says "taken". The right is known by the
cell's name, so the struct may move while nobody has it borrowed.
-/
import Proverb.Machine.Apart

namespace Proverb.Machine.CellLock
open Charter Race

/-- What the word says, for the one who has the deposit there. -/
inductive Word where
  | none | free | taken | bad
  deriving DecidableEq

def Word.join : Word → Word → Word
  | .none, d | d, .none => d
  | _, _ => .bad

/-- `right i`: whole rights to the cell `i` that are out. `word i`: what lies at the word of the lock of `i`. -/
@[ext] structure Stake where
  word : Nat → Word
  right : Nat → Nat

def Fine (d : Word) (n : Nat) : Prop :=
  d ≠ .bad ∧ n ≤ 1 ∧ (d = .free → n = 0)

def Ok (x : Stake) : Prop := ∀ i, Fine (x.word i) (x.right i)

def plus (a b : Stake) : Stake := ⟨fun i => (a.word i).join (b.word i), fun i => a.right i + b.right i⟩

theorem join_comm (d e : Word) : d.join e = e.join d := by cases d <;> cases e <;> rfl
theorem join_assoc (d e f : Word) : (d.join e).join f = d.join (e.join f) := by
  cases d <;> cases e <;> cases f <;> rfl

theorem fine_part {d e : Word} {n m : Nat} (h : Fine (d.join e) (n + m)) : Fine d n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by omega, fun hd => ?_⟩
  · cases d <;> cases e <;> simp_all [Word.join]
  · subst hd; cases e <;> simp_all [Word.join]

instance : Charter Stake where
  join := plus
  valid := Ok
  empty := ⟨fun _ => .none, fun _ => 0⟩
  comm a b := Stake.ext (funext fun _ => join_comm _ _) (funext fun _ => Nat.add_comm _ _)
  assoc a b c := Stake.ext (funext fun _ => join_assoc _ _ _) (funext fun _ => Nat.add_assoc _ _ _)
  unit a := Stake.ext (funext fun i => by change (a.word i).join .none = _; cases a.word i <;> rfl) rfl
  valid_part _ _ h i := fine_part (h i)
  valid_empty _ := by simp [Fine]

/-- Plain use of the value of `i` needs the right to it. -/
def P : Rights Stake (Nat × Access) where
  ok := Ok
  part _ _ h i := fine_part (h i)
  clash a b := a.1 = b.1 ∧ a.2.clash b.2
  allows x a := 1 ≤ x.right a.1
  apart x y a b h ha hb := by
    rintro ⟨e, -⟩
    have := (h a.1).2.1
    change x.right a.1 + y.right a.1 ≤ 1 at this
    rw [← e] at hb; omega

def at_ (i : Nat) (d : Word) (n : Nat) : Stake :=
  ⟨fun j => if j = i then d else .none, fun j => if j = i then n else 0⟩

theorem step {i : Nat} {d d' : Word} {n n' : Nat}
    (h : ∀ e m, Fine (d.join e) (n + m) → Fine (d'.join e) (n' + m)) : P.Exch (at_ i d n) (at_ i d' n') := by
  intro f ok j
  have := ok j
  by_cases e : j = i
  · subst e
    have t : Fine (d.join (f.word j)) (n + f.right j) := by simpa [at_, Charter.join, plus] using this
    simpa [at_, Charter.join, plus] using h _ _ t
  · simpa [at_, Charter.join, plus, e] using this

/-- `lock`, at the step from "free" to "taken": the right comes out. -/
theorem lock (i : Nat) : P.Exch (at_ i .free 0) (at_ i .taken 1) := step fun e m h => by
  cases e <;> simp_all [Fine, Word.join]
/-- `unlock`, by the one who has the right: it goes back. -/
theorem unlock (i : Nat) : P.Exch (at_ i .taken 1) (at_ i .free 0) := step fun e m h => by
  cases e <;> simp_all [Fine, Word.join]; try omega
/-- Whoever has the right finds the word taken. -/
theorem held (i : Nat) (f : Stake) (h : P.ok (join (at_ i .none 1) f)) : f.word i ≠ .free := by
  intro e
  have := (h i).2.2 (by simp [at_, Charter.join, plus, e, Word.join])
  simp [at_, Charter.join, plus] at this

/-- The right to one cell doesn't free the lock of another: this is what the name is for. -/
theorem other_right {i j : Nat} (ne : i ≠ j) :
    ¬ P.Exch (join (at_ i .none 1) (at_ j .taken 0)) (at_ j .free 0) := fun h => by
  -- someone else may hold the right to `j`
  have := (h (at_ j .none 1) (fun k => by
    simp only [Charter.join, plus, at_]
    by_cases a : k = i <;> by_cases b : k = j <;> simp_all [Fine, Word.join])) j
  simp [at_, Charter.join, plus, Word.join, Fine] at this

end Proverb.Machine.CellLock
