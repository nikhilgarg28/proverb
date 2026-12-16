import Proverb.Ledger
import Laws
namespace Corp
open IMM
-- One key per indivisible asset. A holder can split any subportfolio.
inductive Holder where
  | job (id : Nat)
  | cpu (id : Nat)
  | queued
  | finished
  | retired
  deriving DecidableEq, Repr

structure Stake where
  qty : Nat → Nat

def merge (a b : Stake) : Stake := ⟨fun k => a.qty k + b.qty k⟩
def empty : Stake := ⟨fun _ => 0⟩
def valid (a : Stake) := ∀ k, a.qty k ≤ 1

theorem ext {a b : Stake} (h : ∀ i, a.qty i = b.qty i) : a = b := by
  cases a; cases b; congr; exact funext h

instance charter : Proverb.Charter Stake where
  join := merge
  valid := valid
  empty := empty
  comm _ _ := ext fun _ => Nat.add_comm _ _
  assoc _ _ _ := ext fun _ => Nat.add_assoc _ _ _
  unit _ := ext fun _ => rfl
  valid_part _ b h i := Nat.le_trans (Nat.le_add_right _ (b.qty i)) (h i)
  valid_empty _ := Nat.zero_le _

def part (s : Stake) (p : Nat → Bool) : Stake := ⟨fun i => if p i then s.qty i else 0⟩
theorem split (s : Stake) (p : Nat → Bool) :
    merge (part s p) (part s (fun i => !(p i))) = s := by
  apply ext; intro i; cases h : p i <;> simp [merge,part,h]

theorem exclusive {s t : Stake} (v : valid (merge s t)) {k} (h : s.qty k = 1) :
    t.qty k = 0 := by
  have hv := v k; simp only [merge] at hv; omega

abbrev Book (A : Type) := Nat → Option (Holder × A)
variable {A : Type}
def change (b : Book A) (k : Nat) (v : Option (Holder × A)) : Book A :=
  fun i => if i = k then v else b i
@[simp] theorem changed (b : Book A) (k : Nat) (v) : change b k v k = v := by simp [change]
theorem frame (b : Book A) {k i} (ne : i ≠ k) (v) : change b k v i = b i := by simp [change,ne]

def wallet (b : Book A) (h : Holder) : Stake :=
  ⟨fun k => if (b k).map Prod.fst = some h then 1 else 0⟩

-- Exactly one issued unit for each recorded key, including assets held in
-- queue custody. The complement represents all other accounts together.
def rest (b : Book A) (h : Holder) : Stake :=
  ⟨fun k => if (b k).map Prod.fst = some h then 0 else (b k).isSome.toNat⟩
def balanced (b : Book A) (s : Stake) := ∀ k, s.qty k = (b k).isSome.toNat

theorem balance (b : Book A) (h : Holder) : balanced b (merge (wallet b h) (rest b h)) := by
  intro k; cases e : b k <;> simp [merge,wallet,rest,e] <;> split <;> decide
theorem lawful {b : Book A} {s} (ok : balanced b s) : valid s := by
  intro k; rw [ok k]; cases b k <;> simp
theorem apart (b : Book A) {u v : Holder} (ne : u ≠ v) : valid (merge (wallet b u) (wallet b v)) := by
  intro i; simp only [merge,wallet]; split <;> split <;> first | decide | grind

def Exchange (b c : Book A) (s t : Stake) :=
  ∀ f, balanced b (merge s f) → balanced c (merge t f)
theorem exchangeFrame {b c : Book A} {s t} (ok : Exchange b c s t) (z : Stake) :
    Exchange b c (merge s z) (merge t z) := by
  intro f h
  have assoc : ∀ x, merge (merge x z) f = merge x (merge z f) :=
    fun _ => ext fun _ => Nat.add_assoc _ _ _
  rw [assoc] at h ⊢; exact ok _ h

-- All updates that keep the key set preserve every outside holding.
theorem exchange {b c : Book A} (same : ∀ k, (b k).isSome = (c k).isSome) (s : Stake) :
    Exchange b c s s := fun _ h k => (h k).trans (congrArg Bool.toNat (same k))

def move (b : Book A) (u v : Holder) (pick : Nat → Bool) : Book A :=
  fun k => match b k with
    | none => none
    | some (h,a) => some (if h = u ∧ pick k then v else h,a)

theorem moveFrame (b : Book A) (u v pick s) : Exchange b (move b u v pick) s s := by
  apply exchange; intro k; cases h : b k <;> simp [move,h]

theorem transferred {b : Book A} {u k a} (own : b k = some (u,a))
    (v : Holder) {pick : Nat → Bool} (sel : pick k) :
    move b u v pick k = some (v,a) := by simp [move,own,sel]

theorem moveOther {b : Book A} {u k a w} (own : b k = some (w,a))
    (v : Holder) {pick : Nat → Bool} (skip : w ≠ u ∨ ¬pick k) :
    move b u v pick k = b k := by
  rw [own]; simp [move,own]; grind

theorem noDoubleSpend {b : Book A} {i j k a v}
    (h : b k = some (i,a)) (ne : i ≠ j) : b k ≠ some (j,v) := by simp [h,ne]
end Corp
