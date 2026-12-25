/-
Charters (RFC 0080's `Charter`, moved into `foundation` by RFC 0082): how
the stakes of a Corp combine, and joins over finite lists.
-/
namespace Proverb.Machine

class Charter (R : Type _) where
  join : R → R → R
  valid : R → Prop
  empty : R
  comm : ∀ a b, join a b = join b a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  unit : ∀ a, join a empty = a
  valid_part : ∀ a b, valid (join a b) → valid a
  valid_empty : valid empty

namespace Charter
variable {R : Type _} [Charter R]

instance : Std.Associative (α := R) join := ⟨assoc⟩
instance : Std.Commutative (α := R) join := ⟨comm⟩

theorem unit_left (a : R) : join empty a = a := by rw [comm, unit]

theorem left_comm (a b c : R) : join a (join b c) = join b (join a c) := by
  rw [← assoc, comm a b, assoc]

theorem interchange (a b c d : R) :
    join (join a b) (join c d) = join (join a c) (join b d) := by
  rw [assoc, assoc, left_comm b c d]

theorem valid_right (a b : R) (h : valid (join a b)) : valid b :=
  valid_part b a (by rw [comm]; exact h)

/-- The join of `g a` over a list. -/
def big {α : Type _} (l : List α) (g : α → R) : R :=
  l.foldr (fun a acc => join (g a) acc) empty

@[simp] theorem big_nil {α : Type _} (g : α → R) : big [] g = (empty : R) := rfl
@[simp] theorem big_cons {α : Type _} (a : α) (l : List α) (g : α → R) :
    big (a :: l) g = join (g a) (big l g) := rfl

theorem big_congr {α : Type _} (l : List α) (g g' : α → R) (h : ∀ a ∈ l, g a = g' a) :
    big l g = big l g' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [big_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem big_empty {α : Type _} (l : List α) : big l (fun _ => (empty : R)) = empty := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [big_cons]; rw [ih, unit]

theorem big_join {α : Type _} (l : List α) (A B : α → R) :
    big l (fun a => join (A a) (B a)) = join (big l A) (big l B) := by
  induction l with
  | nil => exact (unit _).symm
  | cons a l ih => simp only [big_cons]; rw [ih, interchange]

theorem big_append {α : Type _} (l l' : List α) (g : α → R) :
    big (l ++ l') g = join (big l g) (big l' g) := by
  induction l with
  | nil => exact (unit_left _).symm
  | cons a l ih => simp only [List.cons_append, big_cons, ih, assoc]

/-- Pull one member out of a join over a duplicate-free list. -/
theorem big_erase {α : Type _} [DecidableEq α] (l : List α) (g : α → R) (a : α)
    (ha : a ∈ l) (nd : l.Nodup) : big l g = join (g a) (big (l.erase a) g) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases e : b = a
    · subst e; simp
    · have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm e
        · exact h
      have nd' : l.Nodup := (List.nodup_cons.mp nd).2
      simp only [big_cons, List.erase_cons, beq_iff_eq, e, ite_false]
      rw [ih ha' nd', left_comm]

/-- Changing one member of a duplicate-free list changes the join by it. -/
theorem big_swap {α : Type _} [DecidableEq α] (l : List α) (g g' : α → R) (a : α)
    (ha : a ∈ l) (nd : l.Nodup) (same : ∀ b, b ≠ a → g' b = g b) :
    join (big l g') (g a) = join (big l g) (g' a) := by
  rw [big_erase l g' a ha nd, big_erase l g a ha nd]
  have : big (l.erase a) g' = big (l.erase a) g := by
    apply big_congr
    intro b hb
    apply same
    intro e; subst e
    exact (List.Nodup.not_mem_erase nd) hb
  rw [this, comm (g' a), assoc, comm (g' a), ← assoc, comm (big _ g) (g a)]

/-- A join splits along any test. -/
theorem big_split {α : Type _} (l : List α) (p : α → Bool) (g : α → R) :
    big l g = join (big (l.filter p) g) (big (l.filter (fun a => !p a)) g) := by
  induction l with
  | nil => exact (unit _).symm
  | cons a l ih =>
    cases h : p a
    · simp only [big_cons, List.filter_cons, h, Bool.not_false, ite_true, Bool.false_eq_true,
        ite_false]
      rw [ih, left_comm]
    · simp only [big_cons, List.filter_cons, h, ite_true, Bool.not_true, Bool.false_eq_true,
        ite_false]
      rw [ih, assoc]

/-- Members where `g` is empty can be left out. -/
theorem big_filter_empty {α : Type _} (l : List α) (p : α → Bool) (g : α → R)
    (h : ∀ a ∈ l, p a = false → g a = empty) : big (l.filter p) g = big l g := by
  rw [big_split l p g]
  have : big (l.filter (fun a => !p a)) g = empty := by
    rw [big_congr _ g (fun _ => empty), big_empty]
    intro a ha
    have := List.mem_filter.mp ha
    exact h a this.1 (by simpa using this.2)
  rw [this, unit]

end Charter

/-- One stake per index: what a holder holds in every Corp, by its tag, or
    what a stake says of every block, byte or cell. -/
instance piCharter {ι : Type _} {S : ι → Type _} [inst : ∀ t, Charter (S t)] :
    Charter ((t : ι) → S t) where
  join x y := fun t => Charter.join (x t) (y t)
  valid x := ∀ t, Charter.valid (x t)
  empty := fun _ => Charter.empty
  comm x y := funext fun t => Charter.comm (x t) (y t)
  assoc x y z := funext fun t => Charter.assoc (x t) (y t) (z t)
  unit x := funext fun t => Charter.unit (x t)
  valid_part _ _ h t := Charter.valid_part _ _ (h t)
  valid_empty _ := Charter.valid_empty

/-- The unit charter, for tags no Corp uses. -/
instance unitCharter : Charter Unit where
  join _ _ := ()
  valid _ := True
  empty := ()
  comm _ _ := rfl
  assoc _ _ _ := rfl
  unit _ := rfl
  valid_part _ _ _ := trivial
  valid_empty := trivial

end Proverb.Machine
