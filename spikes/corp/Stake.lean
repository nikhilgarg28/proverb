import Corp

namespace Heap
open Native Proof

/-- A half remembers the actual value. A ticket remembers only this
    owner's contribution to a concurrent counter, modulo 2^32. -/
inductive Stake where
  | none
  | vacant
  | half (v : Word)
  | full (v : Word)
  | ticket (credit : Word)
  | total (v : Word)
  | clash
  deriving Repr, DecidableEq

namespace Stake
def merge : Stake → Stake → Stake
  | .none, b => b
  | a, .none => a
  | .half x, .half y => if x = y then .full x else .clash
  | .ticket a, .ticket b => .total (a + b)
  | _, _ => .clash

theorem symmetric (a b : Stake) : merge a b = merge b a := by
  cases a <;> cases b <;> simp [merge, UInt32.add_comm]
  split <;> rename_i e
  · subst_vars; simp
  · simp [Ne.symm e]

theorem regroup (a b c : Stake) : merge (merge a b) c = merge a (merge b c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | grind [merge]

instance rules : StakeRules Stake where
  join := merge
  empty := .none
  valid s := s ≠ .clash
  comm := symmetric
  assoc := regroup
  unit a := by cases a <;> rfl
  valid_part a b := by
    intro ok e
    subst a
    cases b <;> contradiction
  valid_empty := by decide
end Stake

/-- The general algebra lifts pointwise to arbitrarily many blocks. -/
abbrev Shares := Ptr → Stake
open Proverb.Charter
instance sharesRules : StakeRules Shares where
  join x y := fun i => join (x i) (y i)
  empty := fun _ => empty
  valid r := ∀ i, valid (r i)
  comm x y := funext fun i => comm (x i) (y i)
  assoc x y z := funext fun i => assoc (x i) (y i) (z i)
  unit x := funext fun i => unit (x i)
  valid_empty _ := valid_empty
  valid_part _ _ h i := valid_part _ _ (h i)

def one (p : Ptr) (s : Stake) : Shares := fun i => if i = p then s else .none
abbrev Uninit (p : Ptr) := one p .vacant
abbrev PointsTo (p : Ptr) (v : Word) := one p (.full v)
abbrev Half (p : Ptr) (v : Word) := one p (.half v)
abbrev Ticket (p : Ptr) (v : Word) := one p (.ticket v)
abbrev Counter (p : Ptr) (v : Word) := one p (.total v)

theorem pair (p : Ptr) (a b : Stake) :
    join (one p a) (one p b) = one p (Stake.merge a b) := by
  funext i
  change Stake.merge _ _ = _
  by_cases e : i = p <;> simp [one,e,Stake.merge]

theorem split (p : Ptr) (v : Word) : PointsTo p v = join (Half p v) (Half p v) := by
  rw [pair]; simp [PointsTo, Stake.merge]

theorem combineTickets (p : Ptr) (x y : Word) :
    join (Ticket p x) (Ticket p y) = Counter p (x + y) := pair _ _ _

theorem differentValues (p : Ptr) (x y : Word) (ne : x ≠ y) :
    ¬ valid (join (Half p x) (Half p y)) := by
  intro h
  have bad : Stake.merge (Half p x p) (Half p y p) ≠ .clash := h p
  simp [Half,one,Stake.merge,ne] at bad

/-- The authoritative record comes from the machine. This exact-balance
    Charter also forbids silently losing the last claim on a live block. -/
def record : Option Cell → Stake
  | none => .none
  | some .vacant => .vacant
  | some (.value .plain x) => .full x
  | some (.value .atomic x) => .total x

theorem recordValid (c : Option Cell) : valid (record c) := by
  change record c ≠ .clash
  rcases c with _ | ⟨_ | ⟨_ | _,_⟩⟩ <;> simp [record]

def grants (s : Stake) (a : Access) : Prop :=
  match s with
  | .none | .clash => False
  | .vacant => a = .exclusive
  | .half _ => a = .read
  | .full _ => a = .read ∨ a = .exclusive
  | .ticket _ => a = .atomic
  | .total _ => a = .atomic ∨ a = .exclusive

theorem grows (x y : Stake) (a : Access) (ok : Stake.merge x y ≠ .clash)
    (h : grants x a) : grants (Stake.merge x y) a := by
  cases x <;> cases y <;> simp [grants,Stake.merge] at * <;> grind [grants]

theorem compatible (x y : Stake) (a b : Access) (ok : Stake.merge x y ≠ .clash)
    (h : grants x a) (g : grants y b) : Access.together a b := by
  cases x <;> cases y <;> simp [grants,Stake.merge] at * <;> grind [Access.together]

def corp : Corp Shares where
  permits r i a := grants (r i) a
  inherits x y i a ok := grows (x i) (y i) a (ok i)
  separate x y i a b ok := compatible (x i) (y i) a b (ok i)
  Record := Ptr → Option Cell
  interpret m := m.get
  balanced a issued := ∀ p, issued p = record (a p)
  lawful a issued h i := by rw [h i]; exact recordValid _

theorem boot : Fits corp initial empty := fun _ => rfl

theorem balance {s f : Shares} {m : Memory} :
    Fits corp m (join s f) ↔ ∀ i, Stake.merge (s i) (f i) = record (m.get i) := Iff.rfl

end Heap
