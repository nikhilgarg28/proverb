import Reference.Validity.DecidableLibrary
import Reference.Validity.DecidableTuple

/-! Resolved obligations in the DecidableEq examples. The tuple witnesses
compute with the same heterogeneous product as the arity judgment. -/
namespace Reference.Validity.DecidableCases
open DecidableMember DecidableLibrary

variable {A B : Type}

-- spec: gen.std.decidable-eq logic.decide.forms
theorem absent (x y : A) : call x y none = .error () := rfl

-- spec: gen.std.decidable-eq
theorem both (e : Entry A) (x y z : A) :
    (e.same x y && e.same y z) = true ↔ x = y ∧ y = z :=
  (iff_of_eq (Bool.and_eq_true _ _)).trans (and_congr (e.decides x y) (e.decides y z))

-- spec: gen.std.decidable-eq
def count (e : Entry A) (x : A) : List A → Nat
  | [] => 0
  | y :: ys => if e.same x y then 1 + count e x ys else count e x ys

-- spec: gen.std.decidable-eq
theorem counts (e : Entry A) (x : A) (xs : List A) :
    count e x xs = (xs.filter (fun y => e.same x y)).length ∧
    ∀ y, (e.same x y = true ↔ x = y) := by
  refine ⟨?_,e.decides x⟩
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases h : e.same x y <;> simp [count,List.filter,h,ih,Nat.add_comm]

-- spec: gen.std.decidable-eq
theorem of_lists (x : List Nat) (xs : List (List Nat)) :
    count (list natural) x xs = (xs.filter (fun y => decide (x = y))).length := by
  have agree : (fun y => (list natural).same x y) = (fun y => decide (x = y)) :=
    funext fun y => Bool.eq_iff_iff.mpr (((list natural).decides x y).trans decide_eq_true_iff.symm)
  rw [← agree]
  exact (counts ..).1

-- spec: gen.std.decidable-eq
def pick (e : Entry A) (x y : A) : Nat := if e.same x y then 1 else 2

-- spec: gen.std.decidable-eq
theorem pick_is (e : Entry A) (x y : A) :
    pick e x y = if e.same x y then 1 else 2 := rfl

-- spec: gen.std.decidable-eq
theorem at_nat (x y : Nat) :
    pick natural x y = if Nat.beq x y then 1 else 2 := pick_is natural x y

-- spec: gen.std.decidable-eq
def first (x y : Nat × Nat) := Nat.beq x.1 y.1

-- spec: gen.std.decidable-eq logic.eq
theorem wrong :
    ¬ ∃ body e, install true (.members first body) = .ok e := by
  intro ok
  have law := ((possible ..).mp ok).2
  have clash := (law (0,0) (0,1)).mp rfl
  exact Nat.zero_ne_one (congrArg Prod.snd clash)

-- spec: gen.std.decidable-eq
def fields (A B : Type) (i : Fin 2) : Type :=
  if i.val = 0 then A else B

-- spec: gen.std.decidable-eq
def pair (a : A) (b : B) : (i : Fin 2) → fields A B i
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b

-- spec: gen.std.decidable-eq
def entries (a : Entry A) (b : Entry B) : (i : Fin 2) → Entry (fields A B i)
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b

-- spec: gen.std.decidable-eq
def pairEntry (a : Entry A) (b : Entry B) :=
  DecidableTuple.product (entries a b)

-- spec: gen.std.decidable-eq
theorem pair_selected (a : Entry A) (b : Entry B) :
    DecidableTuple.provide (fun i => some (entries a b i)) = .ok (pairEntry a b) :=
  (DecidableTuple.provided ..).mpr ⟨by decide,fun _ => by simp⟩

-- spec: gen.std.decidable-eq logic.decide.known
theorem nested :
    (pairEntry natural (pairEntry boolean natural)).same
      (pair 1 (pair true 2)) (pair 1 (pair true 2)) = true := rfl

-- spec: gen.std.decidable-eq logic.decide.known
theorem other :
    (pairEntry natural natural).same (pair 1 2) (pair 1 3) = false ∧
    (pairEntry natural natural).same (pair 1 2) (pair 1 3) ≠ true := ⟨rfl,by decide⟩

end Reference.Validity.DecidableCases
