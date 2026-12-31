/-
Trial: an `Arc` whose count is a cell inside the struct that it guards,

    struct Block<T> { count: Cell<usize, Owners>, value: T }

A handle is a token. It allows reading the block's plain bytes and atomic
steps on the count, as a part of a claim to the block would. The deposit at the
count says how many tokens are out. There is no claim to the count alone.
-/
import Proverb.Machine.Apart

namespace Proverb.Machine.CellCount
open Charter Race

/-- What lies at the count. -/
inductive Dep where
  | none | some (n : Nat) | bad
  deriving DecidableEq

def Dep.join : Dep → Dep → Dep
  | .none, d | d, .none => d
  | _, _ => .bad

@[ext] structure Stake where
  /-- Claims to the whole block, for plain use. -/
  whole : Nat
  dep : Dep
  tokens : Nat

def Ok (x : Stake) : Prop :=
  x.dep ≠ .bad ∧ x.whole ≤ 1 ∧ (x.whole = 1 → x.dep = .none ∧ x.tokens = 0) ∧
    ∀ n, x.dep = .some n → x.tokens ≤ n

def plus (a b : Stake) : Stake := ⟨a.whole + b.whole, a.dep.join b.dep, a.tokens + b.tokens⟩

theorem plus_comm (a b : Stake) : plus a b = plus b a := by
  obtain ⟨_, d, _⟩ := a; obtain ⟨_, e, _⟩ := b
  cases d <;> cases e <;> simp [plus, Dep.join, Nat.add_comm]

theorem plus_assoc (a b c : Stake) : plus (plus a b) c = plus a (plus b c) := by
  obtain ⟨_, d, _⟩ := a; obtain ⟨_, e, _⟩ := b; obtain ⟨_, f, _⟩ := c
  cases d <;> cases e <;> cases f <;> simp [plus, Dep.join, Nat.add_assoc]

theorem ok_part (a b : Stake) (h : Ok (plus a b)) : Ok a := by
  obtain ⟨w, d, k⟩ := a; obtain ⟨w', e, k'⟩ := b
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [plus] at *
  refine ⟨?_, by simp; omega, fun hw => ?_, fun n hn => ?_⟩
  · cases d <;> cases e <;> simp_all [Dep.join]
  · simp only at hw
    have := h3 (by omega)
    refine ⟨?_, by simp; omega⟩
    cases d <;> cases e <;> simp_all [Dep.join]
  · simp only at hn; subst hn
    cases e <;> simp_all [Dep.join]
    omega

instance : Charter Stake where
  join := plus
  valid := Ok
  empty := ⟨0, .none, 0⟩
  comm := plus_comm
  assoc := plus_assoc
  unit a := by obtain ⟨_, d, _⟩ := a; cases d <;> simp [plus, Dep.join]
  valid_part := ok_part
  valid_empty := by simp [Ok]

def whole : Stake := ⟨1, .none, 0⟩
def token : Stake := ⟨0, .none, 1⟩
def lies (n : Nat) : Stake := ⟨0, .some n, 0⟩

/-- An access of one byte of the block: does the byte belong to the count? -/
def allows (x : Stake) : Bool × Access → Prop
  | (_, .write) => 1 ≤ x.whole
  | (count, .read) => 1 ≤ x.whole ∨ 1 ≤ x.tokens ∧ count = false
  | (count, .atomic) => 1 ≤ x.whole ∨ 1 ≤ x.tokens ∧ count = true

/-- The rights that `no_race` is about: nothing that may be out together clashes. -/
def P : Rights Stake (Bool × Access) where
  ok := Ok
  part := ok_part
  clash a b := a.1 = b.1 ∧ a.2.clash b.2
  allows := allows
  apart x y a b h ha hb := by
    obtain ⟨-, h2, h3, -⟩ := (h : Ok (plus x y))
    change x.whole + y.whole ≤ 1 at h2
    have h3 : x.whole + y.whole = 1 → x.tokens + y.tokens = 0 := fun e => (h3 e).2
    rintro ⟨e, cl⟩
    obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b
    cases (e : c = c')
    cases a <;> cases b <;> simp [allows, Access.clash] at ha hb cl
    all_goals
      by_cases one : x.whole + y.whole = 1
      · have := h3 one; first | omega | (cases c <;> simp_all <;> omega)
      · first | omega | (cases c <;> simp_all <;> omega)

theorem swap {a b : Stake} (h : ∀ w d k, Ok (plus a ⟨w, d, k⟩) → Ok (plus b ⟨w, d, k⟩)) : P.Exch a b :=
  fun ⟨w, d, k⟩ => h w d k

macro "books" : tactic => `(tactic|
  (intro w d k ⟨h1, h2, h3, h4⟩
   cases d <;> simp_all [Ok, plus, Charter.join, whole, token, lies, Dep.join] <;> omega))

/-- `new`: the block was written with count 1, and its owner starts sharing it. -/
theorem new : P.Exch whole (join token (lies 1)) := swap (by books)
/-- `clone`: the count goes from `n` to `n + 1`, and one more token is out. -/
theorem clone (n : Nat) : P.Exch (lies n) (join token (lies (n + 1))) := swap (by books)
/-- `drop` of a handle that isn't the last. -/
theorem drop (n : Nat) : P.Exch (join token (lies (n + 1))) (lies n) := swap (by books)
/-- The last `drop`: all of the block is its own again, the count included. -/
theorem last : P.Exch (join token (lies 1)) whole := swap (by books)
/-- Who holds a handle finds that the count isn't zero. -/
theorem seen (n : Nat) (f : Stake) (h : P.ok (join (join token (lies n)) f)) : 1 ≤ n := by
  obtain ⟨w, d, k⟩ := f
  obtain ⟨h1, -, -, h4⟩ := h
  cases d <;> simp_all [plus, Charter.join, token, lies, Dep.join]; omega

/-- With a cell that anyone may store to, one could store 1 while two handles are
    out. So the cell's type has to say which rule holds for it. -/
theorem free_store : ¬ P.Exch (lies 2) (lies 1) := fun h => by
  have := (h ⟨0, .none, 2⟩ (by simp [P, Ok, Charter.join, plus, lies, Dep.join])).2.2.2 1 rfl
  simp [Charter.join, plus, lies] at this

end Proverb.Machine.CellCount
