/-
The authoritative-set resource of examples/arena.prvb: one piece holds the
full set of live keys, and other pieces each own some keys.

All the laws of `Resource` are proved, including associativity, which the
example leaves unwritten, and the two updates the arena uses.
-/
import Proverb.Ledger

namespace Proverb

/-- A set of keys. -/
abbrev KSet := Nat → Prop

namespace KSet
def union (f g : KSet) : KSet := fun x => f x ∨ g x
def disjoint (f g : KSet) : Prop := ∀ x, ¬ (f x ∧ g x)
def subset (f s : KSet) : Prop := ∀ x, f x → s x
def empty : KSet := fun _ => False
def single (k : Nat) : KSet := fun x => x = k
def without (f : KSet) (k : Nat) : KSet := fun x => f x ∧ x ≠ k

theorem union_comm (f g : KSet) : union f g = union g f := by
  funext x; exact propext Or.comm
theorem union_assoc (f g h : KSet) : union (union f g) h = union f (union g h) := by
  funext x; exact propext or_assoc
theorem union_empty (f : KSet) : union f empty = f := by
  funext x; simp [union, empty]
theorem disjoint_comm (f g : KSet) : disjoint f g ↔ disjoint g f := by
  constructor <;> intro h x ⟨a, b⟩ <;> exact h x ⟨b, a⟩
theorem disjoint_empty (f : KSet) : disjoint f empty := fun _ h => h.2
theorem disjoint_union_left (f g h : KSet) :
    disjoint (union f g) h ↔ disjoint f h ∧ disjoint g h := by
  constructor
  · intro d; exact ⟨fun x ⟨a, b⟩ => d x ⟨Or.inl a, b⟩, fun x ⟨a, b⟩ => d x ⟨Or.inr a, b⟩⟩
  · intro ⟨d1, d2⟩ x ⟨a, b⟩
    cases a with
    | inl a => exact d1 x ⟨a, b⟩
    | inr a => exact d2 x ⟨a, b⟩
theorem disjoint_union_right (f g h : KSet) :
    disjoint f (union g h) ↔ disjoint f g ∧ disjoint f h := by
  rw [disjoint_comm, disjoint_union_left, disjoint_comm g f, disjoint_comm h f]
end KSet

inductive AuthSet where
  /-- the full set of live keys, if held here; and the keys owned -/
  | parts (s : Option KSet) (f : KSet)
  | bad

namespace AuthSet
open KSet Classical

noncomputable def glue (s : Option KSet) (f : KSet) (ok : Prop) : AuthSet :=
  if ok then parts s f else bad

noncomputable def join : AuthSet → AuthSet → AuthSet
  | bad, _ => bad
  | parts _ _, bad => bad
  | parts none f, parts t g => glue t (union f g) (disjoint f g)
  | parts (some x) f, parts none g => glue (some x) (union f g) (disjoint f g)
  | parts (some _) _, parts (some _) _ => bad

def valid : AuthSet → Prop
  | parts none _ => True
  | parts (some s) f => subset f s
  | bad => False

def empty : AuthSet := parts none KSet.empty

def auth (s : KSet) : AuthSet := parts (some s) KSet.empty
def frag (f : KSet) : AuthSet := parts none f
def both (s f : KSet) : AuthSet := parts (some s) f

theorem join_comm (a b : AuthSet) : join a b = join b a := by
  cases a with
  | bad => cases b <;> simp [join]
  | parts s f =>
    cases b with
    | bad => simp [join]
    | parts t g =>
      cases s <;> cases t <;>
        simp [join, glue, union_comm f g, disjoint_comm f g]

theorem join_bad_right (a : AuthSet) : join a bad = bad := by
  cases a <;> simp [join]

theorem join_unit (a : AuthSet) : join a empty = a := by
  cases a with
  | bad => simp [join]
  | parts s f => cases s <;> simp [join, empty, glue, union_empty, disjoint_empty]

theorem join_assoc (a b c : AuthSet) : join (join a b) c = join a (join b c) := by
  cases a with
  | bad => simp [join]
  | parts s f =>
    cases b with
    | bad => cases s <;> simp [join]
    | parts t g =>
      cases c with
      | bad => simp [join_bad_right]
      | parts u h =>
          cases s <;> cases t <;> cases u <;>
            by_cases d1 : disjoint f g <;> by_cases d2 : disjoint g h <;> by_cases d3 : disjoint f h <;>
            simp [join, glue, d1, d2, d3, disjoint_union_left, disjoint_union_right, union_assoc]

theorem valid_part (a b : AuthSet) (v : valid (join a b)) : valid a := by
  cases a with
  | bad => simp [join, valid] at v
  | parts s f =>
    cases s with
    | none => trivial
    | some x =>
      cases b with
      | bad => simp [join, valid] at v
      | parts t g =>
        cases t with
        | some _ => simp [join, valid] at v
        | none =>
          by_cases d : disjoint f g
          · simp [join, glue, d, valid] at v
            exact fun k hk => v k (Or.inl hk)
          · simp [join, glue, d, valid] at v

noncomputable instance : Resource AuthSet where
  join := join
  valid := valid
  empty := empty
  comm := join_comm
  assoc := join_assoc
  unit := join_unit
  valid_part := valid_part
  valid_empty := by simp [valid, empty]

/-- Inserting a key that is not live: the holder of the full set and of the
keys `f` may add `k` to both, whatever the other pieces are. -/
theorem grow_ok (s f : KSet) (k : Nat) (fresh : ¬ s k) (fr : AuthSet)
    (v : valid (join (both s f) fr)) :
    valid (join (both (union s (single k)) (union f (single k))) fr) := by
  cases fr with
  | bad => simp [join, both, valid] at v
  | parts t g =>
    cases t with
    | some _ => simp [join, both, valid] at v
    | none =>
      by_cases d : disjoint f g
      · simp [join, both, glue, d, valid] at v
        have dk : disjoint (union f (single k)) g := by
          intro x ⟨hx, hg⟩
          cases hx with
          | inl hf => exact d x ⟨hf, hg⟩
          | inr hk => exact fresh (hk ▸ v x (Or.inr hg))
        simp [join, both, glue, dk, valid]
        intro x hx
        cases hx with
        | inl h1 =>
          cases h1 with
          | inl hf => exact Or.inl (v x (Or.inl hf))
          | inr hk => exact Or.inr hk
        | inr hg => exact Or.inl (v x (Or.inr hg))
      · simp [join, both, glue, d, valid] at v

/-- Removing a key that this piece owns. -/
theorem shrink_ok (s f : KSet) (k : Nat) (fr : AuthSet) (own : f k)
    (v : valid (join (both s f) fr)) :
    valid (join (both (without s k) (without f k)) fr) := by
  cases fr with
  | bad => simp [join, both, valid] at v
  | parts t g =>
    cases t with
    | some _ => simp [join, both, valid] at v
    | none =>
      by_cases d : disjoint f g
      · simp [join, both, glue, d, valid] at v
        have dk : disjoint (without f k) g := fun x ⟨hx, hg⟩ => d x ⟨hx.1, hg⟩
        simp [join, both, glue, dk, valid]
        intro x hx
        cases hx with
        | inl h1 => exact ⟨v x (Or.inl h1.1), h1.2⟩
        | inr hg => exact ⟨v x (Or.inr hg), fun e => d k ⟨own, e ▸ hg⟩⟩
      · simp [join, both, glue, d, valid] at v

/-- A piece that owns `k`, held beside the full set, shows `k` is live
(the arena's `auth_has`). -/
theorem auth_has (s f g : KSet) (k : Nat) (own : g k)
    (v : valid (join (both s f) (frag g))) : s k := by
  by_cases d : disjoint f g
  · simp [join, both, frag, glue, d, valid] at v
    exact v k (Or.inr own)
  · simp [join, both, frag, glue, d, valid] at v

end AuthSet
end Proverb
