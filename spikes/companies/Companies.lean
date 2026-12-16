import Proverb.Memory

/- A Company parameterized by its balance predicate. Stakes are counts of
   named rights. Assets are full permissions for distinct logical cells.
   Company identity is implicit in each application of the rule. -/
namespace Companies
open Proverb

structure Cell where
  origin : Nat
  slot : Nat
  deriving DecidableEq, Repr

abbrev Assets := Cell → Nat
def single (i : Cell) (n : Nat) : Assets := fun j => if j = i then n else 0

variable {T : Type}
scoped instance : Add (T → Nat) := ⟨fun a b i => a i + b i⟩
@[simp] theorem point (a b : T → Nat) (i : T) : (a + b) i = a i + b i := rfl
abbrev Stakes (T : Type) := T → Nat
def issue [DecidableEq T] (i : T) (n := 1) : Stakes T :=
  fun j => if j = i then n else 0

/-- x is the deposit and y the withdrawal. Every external shareholder
    keeps the very same stake f. Each full cell can occur at most once. -/
def Exchange (R : Stakes T → Assets → Prop)
    (p : Stakes T) (x : Assets) (q : Stakes T) (y : Assets) : Prop :=
  ∀ f s, R (p + f) s → ∃ t, R (q + f) t ∧
    (∀ i, s i + x i ≤ 1) ∧ s + x = t + y

def Fits (resolve : Cell → Nat) (st : MState) (ps : Perms) (a : Assets) : Prop :=
  (∀ i j, a i = 1 → a j = 1 → resolve i = resolve j → i = j) ∧
  Agree st.heap ps ∧
  ∀ c, a c ≤ 1 ∧ (a c = 1 → ps (resolve c) = some .pointsTo)

theorem preserve {R : Stakes T → Assets → Prop} {p q f : Stakes T}
    {x y s outside : Assets} {resolve : Cell → Nat} {st : MState} {ps : Perms}
    (h : Exchange R p x q y) (ok : R (p + f) s)
    (before : Fits resolve st ps (s + x + outside)) :
    ∃ t, R (q + f) t ∧ Fits resolve st ps (t + y + outside) := by
  obtain ⟨t,ht,_,e⟩ := h f s ok
  exact ⟨t,ht,e ▸ before⟩

theorem frame {R : Stakes T → Assets → Prop} {p q : Stakes T}
    {x y : Assets} (h : Exchange R p x q y) (extra : Stakes T) :
    Exchange R (p + extra) x (q + extra) y := by
  intro f s hs
  have assoc (a : Stakes T) : a + extra + f = a + (extra + f) :=
    funext fun _ => Nat.add_assoc ..
  rw [assoc] at hs
  rw [assoc]
  exact h _ _ hs

/-- Tie one independently managed permission to its exact origin and slot.
    This permits a small numerical proof per library, with a single proof
    here that the withdrawn cell is exactly the deposited cell. -/
def At (i : Cell) (R : Stakes T → Nat → Prop) (p : Stakes T) (s : Assets) :=
  ∃ n, R p n ∧ s = single i n

theorem exactCell {i : Cell} {R : Stakes T → Nat → Prop} {p q : Stakes T}
    {x y : Nat}
    (h : ∀ f n, R (p + f) n → ∃ m, R (q + f) m ∧ n + x ≤ 1 ∧ n + x = m + y) :
    Exchange (At i R) p (single i x) q (single i y) := by
  rintro f _ ⟨n,hn,rfl⟩
  obtain ⟨m,hm,hv,he⟩ := h f n hn
  refine ⟨single i m, ⟨m, hm, rfl⟩, ?_, ?_⟩
  · intro j
    by_cases e : j = i <;> simp [single,e,hv]
  · funext j
    change single i n j + single i x j = single i m j + single i y j
    by_cases e : j = i <;> simp [single,e,he]

theorem noSubstitution (i j : Cell) (ne : i ≠ j) : single i 1 ≠ single j 1 := by
  intro eq
  have := congrFun eq i
  simp [single,ne] at this

namespace Lifetime

inductive Right where
  | live | canEdit | mustReturn | readView | claim | claimed | ended
  deriving DecidableEq
open Right

/-- A fresh one-cell loan. The ended and readView records may have multiple
    witnesses. No checkout can coexist with an ended witness. -/
def balanced (Q : Nat) (p : Stakes Right) (s : Nat) : Prop :=
  ((p ended = 0 ∧ p live + p mustReturn = Q) ∨
   (0 < p ended ∧ p live = 0 ∧ p mustReturn = 0)) ∧
  ((p canEdit + p mustReturn = 1 ∧ p readView = 0) ∨
   (p canEdit + p mustReturn = 0 ∧ 0 < p readView)) ∧
  p claim + p claimed = 1 ∧ (p claimed = 0 ∨ 0 < p ended) ∧
  p mustReturn + p claimed + s = 1

abbrev initial (Q : Nat) := issue live Q + issue canEdit + issue claim

theorem lend (i : Cell) (Q : Nat) :
    At i (balanced Q) (initial Q) (single i 1) := by
  exact ⟨1,by simp [balanced,initial,issue],rfl⟩

/-- Splitting Live is just redistributing counts. The reverse equality joins. -/
theorem splitLive (a b : Nat) : issue live (a+b) = issue live a + issue live b := by
  funext k; by_cases e : k = live <;> simp [issue,e]

theorem openEdit (i : Cell) (Q : Nat) :
    Exchange (At i (balanced Q)) (issue live + issue canEdit) (single i 0)
      (issue mustReturn) (single i 1) := by
  apply exactCell
  intro f n h
  refine ⟨0, ?_⟩
  simp [balanced,issue] at *
  omega

theorem closeEdit (i : Cell) (Q : Nat) :
    Exchange (At i (balanced Q)) (issue mustReturn) (single i 1)
      (issue live + issue canEdit) (single i 0) := by
  apply exactCell
  intro f n h
  refine ⟨1, ?_⟩
  simp [balanced,issue] at *
  omega

theorem freeze (i : Cell) (Q : Nat) :
    Exchange (At i (balanced Q)) (issue canEdit) (single i 0)
      (issue readView) (single i 0) := by
  apply exactCell
  intro f n h
  refine ⟨n, ?_⟩
  simp [balanced,issue] at *
  omega

theorem copyFrozen (i : Cell) (Q : Nat) :
    Exchange (At i (balanced Q)) (issue readView) (single i 0)
      (issue readView 2) (single i 0) := by
  apply exactCell
  intro f n h
  refine ⟨n, ?_⟩
  simp [balanced,issue] at *
  omega

/-- A copy of a shared view may remain with someone else. -/
theorem cannotThaw (i : Cell) (Q : Nat) :
    ¬ Exchange (At i (balanced Q)) (issue readView) (single i 0)
      (issue canEdit) (single i 0) := by
  intro ex
  let f := issue readView + issue live Q + issue claim
  have ok : At i (balanced Q) (issue readView + f) (single i 1) :=
    ⟨1,by simp [balanced,issue,f],rfl⟩
  obtain ⟨_,⟨_,bad,_⟩,_⟩ := ex _ _ ok
  simp [balanced,issue,f] at bad

theorem mayRead (Q n : Nat) (f : Stakes Right)
    (h : balanced Q (issue live + issue readView + f) n) : n = 1 := by
  simp [balanced,issue] at h
  omega

theorem retire (i : Cell) (Q : Nat) (pos : 0 < Q) :
    Exchange (At i (balanced Q)) (issue live Q) (single i 0)
      (issue ended) (single i 0) := by
  apply exactCell
  intro f n h
  refine ⟨n, ?_⟩
  simp [balanced,issue] at *
  omega

theorem redeem (i : Cell) (Q : Nat) :
    Exchange (At i (balanced Q)) (issue ended + issue claim) (single i 0)
      (issue ended + issue claimed) (single i 1) := by
  apply exactCell
  intro f n h
  refine ⟨0, ?_⟩
  simp [balanced,issue] at *
  omega

theorem noEarly (i : Cell) (Q : Nat) :
    ¬ Exchange (At i (balanced Q)) (issue claim) (single i 0)
      (issue claimed) (single i 1) := by
  intro h
  have ok : At i (balanced Q) (issue claim + (issue live Q + issue canEdit)) (single i 1) :=
    ⟨1,by simp [balanced,issue],rfl⟩
  obtain ⟨_,⟨_,bad,_⟩,_⟩ := h _ _ ok
  simp [balanced,issue] at bad

theorem noRevival (i : Cell) (Q : Nat) (pos : 0 < Q) :
    ¬ Exchange (At i (balanced Q)) (issue ended) (single i 0)
      (issue live Q) (single i 0) := by
  intro h
  -- Someone else may have retained an Ended witness.
  have ok : At i (balanced Q) (issue ended + (issue ended + issue claim + issue canEdit))
      (single i 1) := ⟨1,by simp [balanced,issue],rfl⟩
  obtain ⟨_,⟨_,bad,_⟩,_⟩ := h _ _ ok
  simp [balanced,issue] at bad
  omega

theorem noRetireDuringEdit (Q n : Nat) (f : Stakes Right) :
    ¬ balanced Q (issue live Q + issue mustReturn + f) n := by
  simp [balanced,issue]
  omega

end Lifetime
end Companies
