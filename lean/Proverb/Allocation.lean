/-
  mem.alloc.ledger and RFC 0077. There is one asset per allocator.
  Each address in its authoritative map carries either the current
  nonzero size or zero for an unused address. Each fragment belongs
  to one entry. The payload and its loans live on the heap ledger.
-/
import Proverb.Identity
import Proverb.Partial

namespace Proverb.Allocation
open Charter

inductive Entry where
  | absent
  | size (bytes : Nat)
  | conflict

def combine : Entry → Entry → Entry
  | .absent, b => b
  | a, .absent => a
  | _, _ => .conflict

theorem comm_entry (x y : Entry) : combine x y = combine y x := by
  cases x <;> cases y <;> rfl

theorem assoc_entry (x y z : Entry) :
    combine (combine x y) z = combine x (combine y z) := by
  cases x <;> cases y <;> cases z <;> rfl

structure Piece where
  authority : Entry
  fragment : Entry

def add (x y : Piece) : Piece :=
  ⟨combine x.authority y.authority, combine x.fragment y.fragment⟩

def Valid : Piece → Prop
  | ⟨.conflict, _⟩ | ⟨_, .conflict⟩ => False
  | ⟨.size n, .size m⟩ => 0 < m ∧ n = m
  | ⟨.absent, .size m⟩ => 0 < m
  | _ => True

def unitPiece : Piece := ⟨.absent, .absent⟩

theorem valid_left (x y : Piece) (h : Valid (add x y)) : Valid x := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Valid, add, combine]

structure Stake where
  atAddr : Nat → Piece

instance ledger : Charter Stake where
  join x y := ⟨fun a => add (x.atAddr a) (y.atAddr a)⟩
  valid x := ∀ a, Valid (x.atAddr a)
  empty := ⟨fun _ => unitPiece⟩
  comm x y := by simp [add, comm_entry]
  assoc x y z := by simp [add, assoc_entry]
  unit x := by
    congr 1
    funext a
    rcases h : x.atAddr a with ⟨b,c⟩
    cases b <;> cases c <;> rfl
  valid_part x y h a := valid_left _ _ (h a)
  valid_empty _ := by trivial

def authority (sizes : Nat → Nat) : Stake :=
  ⟨fun a => ⟨.size (sizes a), .absent⟩⟩

def block (base bytes : Nat) : Stake :=
  ⟨fun a => if a = base ∧ 0 < bytes then ⟨.absent, .size bytes⟩ else unitPiece⟩

theorem no_allocation (base : Nat) : block base 0 = empty := by
  simp [block, Charter.empty]

theorem exact_size (sizes : Nat → Nat) (base bytes : Nat) (pos : 0 < bytes)
    (h : valid (join (authority sizes) (block base bytes))) : sizes base = bytes := by
  have v := h base
  simpa [Charter.join, add, authority, block, pos, combine, Valid] using v

theorem unique (a m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    ¬valid (join (block a m) (block a n)) := by
  intro h
  have v := h a
  simp [Charter.join, add, block, hm, hn, combine, Valid] at v

def change (sizes : Nat → Nat) (a bytes : Nat) : Nat → Nat :=
  fun b => if b = a then bytes else sizes b

/-- When the allocator owns both the map and the fragment (or the
    address is unused), no competing frame can mention this address. -/
theorem isolated (f : Piece) (n : Nat)
    (h : Valid (add (add ⟨.size n, .absent⟩
      (if 0 < n then ⟨.absent, .size n⟩ else unitPiece)) f)) : f = unitPiece := by
  rcases f with ⟨b,c⟩
  cases n <;> cases b <;> cases c <;> simp_all [add, Valid, combine, unitPiece]
  omega

theorem update_frame (sizes : Nat → Nat) (a bytes : Nat) (f : Stake)
    (v : valid (join (join (authority sizes) (block a (sizes a))) f)) :
    valid (join (join (authority (change sizes a bytes)) (block a bytes)) f) := by
  intro b
  have h := v b
  by_cases e : b = a
  · subst b
    simp only [Charter.join, authority, block, true_and] at h
    have none := isolated _ _ h
    cases bytes <;> simp [Charter.join, authority, block, change, none, Valid, add, unitPiece, combine]
  · simpa [Charter.join, authority, block, change, e] using h

private theorem set_twice (l : Ledger Stake) (a : Nat) (xs ys : List Stake) :
    (l.set a xs).set a ys = l.set a ys := by
  funext k
  by_cases h : k = a <;> simp [Ledger.set, h]

theorem allocate (w : World Stake) (allocator a bytes : Nat) (sizes : Nat → Nat)
    (rest : List Stake) (unused : sizes a = 0) (_positive : 0 < bytes)
    (owned : (w.ledger allocator).Perm (authority sizes :: rest)) :
    WorldSteps w { w with
      ledger := w.ledger.set allocator
        (authority (change sizes a bytes) :: block a bytes :: rest) } := by
  have frame := update_frame sizes a bytes
  rw [unused, no_allocation, unit] at frame
  have update := WorldStep.update w allocator _ _ rest owned frame
  let next := authority (change sizes a bytes)
  let fragment := block a bytes
  let mid := { w with ledger := w.ledger.set allocator (join next fragment :: rest) }
  have separate := WorldStep.split mid allocator next fragment rest (by simp [mid, Ledger.set])
  have steps := WorldSteps.tail (.tail (.refl _) update) separate
  simpa only [mid, set_twice] using steps

theorem free (w : World Stake) (allocator a bytes : Nat) (sizes : Nat → Nat)
    (rest : List Stake) (pos : 0 < bytes) (inv : Inv w.ledger)
    (owned : (w.ledger allocator).Perm (authority sizes :: block a bytes :: rest)) :
    WorldSteps w { w with
      ledger := w.ledger.set allocator
        (authority (change sizes a 0) :: rest) } := by
  have h := inv allocator
  rw [sum_perm owned, sum, sum, ← assoc] at h
  have same := exact_size sizes a bytes pos (valid_part _ _ h)
  have frame := update_frame sizes a 0
  rw [same, no_allocation, unit] at frame
  have merge := WorldStep.merge w allocator _ _ rest owned
  let both := join (authority sizes) (block a bytes)
  let mid := { w with ledger := w.ledger.set allocator (both :: rest) }
  have release := WorldStep.update mid allocator both _ rest (by simp [mid, Ledger.set]) frame
  have steps := WorldSteps.tail (.tail (.refl _) merge) release
  simpa only [mid, set_twice] using steps

open Partial

def backing (allocator : Nat) (l : Layout α) (r : Reserve α) : Nat × Stake :=
  (allocator, block r.address (l.size * (r.live.length + r.spare.length)))

theorem release_backing (allocator : Nat) (l : Layout α) (r : Reserve α)
    (slots : Fin r.spare.length → Option α) :
    backing allocator l (r.release slots) = backing allocator l r := by
  simp [backing, Reserve.release]

/-- A reservation keeps its original allocator and exact allocation
    through a commit. The address alone cannot identify the owner. -/
theorem commit_backing (allocator : Nat) (l : Layout α) (r : Reserve α)
    (values : List α) (ready : Ready r values) :
    backing allocator l (commit r values ready) = backing allocator l r := by
  obtain ⟨_, _, addr, _, capacity, _⟩ := commit_spec r values ready
  unfold backing
  rw [addr, capacity]

theorem different_allocator (l : Layout α) (r : Reserve α) (h : original ≠ other) :
    backing original l r ≠ backing other l r :=
  fun e => h (congrArg Prod.fst e)

theorem zero_stride (allocator : Nat) (l : Layout α) (r : Reserve α) (z : l.size = 0) :
    backing allocator l r = (allocator, empty) := by
  simp [backing, z, no_allocation]

end Proverb.Allocation
