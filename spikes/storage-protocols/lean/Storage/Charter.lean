/-
Charters: how Stakes combine (the five laws of `std::perm::Charter`), and
joins over finite families.
-/
namespace Storage

class Charter (R : Type) where
  join : R → R → R
  valid : R → Prop
  empty : R
  comm : ∀ a b, join a b = join b a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  unit : ∀ a, join a empty = a
  valid_part : ∀ a b, valid (join a b) → valid a
  valid_empty : valid empty

namespace Charter
variable {R : Type} [Charter R]

instance : Std.Associative (α := R) join := ⟨assoc⟩
instance : Std.Commutative (α := R) join := ⟨comm⟩

theorem unit_left (a : R) : join empty a = a := by rw [comm, unit]

theorem left_comm (a b c : R) : join a (join b c) = join b (join a c) := by
  rw [← assoc, comm a b, assoc]

theorem valid_right (a b : R) (h : valid (join a b)) : valid b :=
  valid_part b a (by rw [comm]; exact h)

/-- Join of `g a` over a list. -/
def big {α : Type} (l : List α) (g : α → R) : R :=
  l.foldr (fun a acc => join (g a) acc) empty

@[simp] theorem big_nil {α : Type} (g : α → R) : big [] g = (empty : R) := rfl
@[simp] theorem big_cons {α : Type} (a : α) (l : List α) (g : α → R) :
    big (a :: l) g = join (g a) (big l g) := rfl

theorem big_congr {α : Type} (l : List α) (g g' : α → R) (h : ∀ a ∈ l, g a = g' a) :
    big l g = big l g' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [big_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- Pull one member out of a join over a duplicate-free list. -/
theorem big_erase {α : Type} [DecidableEq α] (l : List α) (g : α → R) (a : α)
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

/-- Change one member of a family: the join changes only in that member. -/
theorem big_update {α : Type} [DecidableEq α] (l : List α) (g : α → R) (a : α) (v : R)
    (ha : a ∈ l) (nd : l.Nodup) :
    big l (fun b => if b = a then v else g b) = join v (big (l.erase a) g) := by
  rw [big_erase l _ a ha nd]
  simp only [ite_true]
  congr 1
  apply big_congr
  intro b hb
  have : b ≠ a := by
    intro e; subst e
    exact (List.Nodup.not_mem_erase nd) hb
  simp [this]

theorem interchange (a b c d : R) : join (join a b) (join c d) = join (join a c) (join b d) := by
  rw [assoc, assoc, left_comm b c d]

theorem big_join {α : Type} (l : List α) (A B : α → R) :
    big l (fun a => join (A a) (B a)) = join (big l A) (big l B) := by
  induction l with
  | nil => exact (unit _).symm
  | cons a l ih => simp only [big_cons]; rw [ih, interchange]

theorem big_empty {α : Type} (l : List α) : big l (fun _ => (empty : R)) = empty := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [big_cons]; rw [ih, unit]

theorem big_perm {α : Type} {l₁ l₂ : List α} (g : α → R) (h : l₁.Perm l₂) : big l₁ g = big l₂ g := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [big_cons, ih]
  | swap x y l => simp only [big_cons]; exact left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem big_single {α : Type} [DecidableEq α] (l : List α) (a : α) (v : R) (ha : a ∈ l) (nd : l.Nodup) :
    big l (fun b => if b = a then v else empty) = v := by
  have := big_update l (fun _ => (empty : R)) a v ha nd
  rw [this, big_empty, unit]

/-- Joining in idempotent elements already present changes nothing. -/
theorem big_absorb {α : Type} [DecidableEq α] (l L : List α) (g : α → R) (nd : L.Nodup)
    (sub : ∀ a ∈ l, a ∈ L) (idem : ∀ a ∈ L, join (g a) (g a) = g a) :
    join (big l g) (big L g) = big L g := by
  induction l with
  | nil => exact unit_left _
  | cons a l ih =>
    rw [big_cons, assoc, ih (fun b hb => sub b (List.mem_cons_of_mem _ hb))]
    have ha := sub a List.mem_cons_self
    rw [big_erase L g a ha nd, ← assoc, idem a ha]

theorem big_filter {α : Type} (l : List α) (p : α → Bool) (g : α → R) :
    big l (fun a => if p a = true then g a else empty) = big (l.filter p) g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a = true
    · simp only [big_cons, h, ite_true, List.filter_cons_of_pos h, ih]
    · have h' : p a = false := by simpa using h
      simp only [big_cons, h', List.filter_cons_of_neg h, ih, Bool.false_eq_true, ite_false, unit_left]

theorem big_indicator {α : Type} [DecidableEq α] (l s : List α) (g : α → R)
    (nl : l.Nodup) (ns : s.Nodup) (sub : ∀ a ∈ s, a ∈ l) :
    big l (fun a => if a ∈ s then g a else empty) = big s g := by
  induction l generalizing s with
  | nil =>
    have : s = [] := by
      cases s with
      | nil => rfl
      | cons b _ => exact absurd (sub b (by simp)) (by simp)
    subst this; rfl
  | cons a l ih =>
    have nal : a ∉ l := (List.nodup_cons.mp nl).1
    have nl' : l.Nodup := (List.nodup_cons.mp nl).2
    simp only [big_cons]
    by_cases ha : a ∈ s
    · simp only [ha, ite_true]
      rw [big_perm g (List.perm_cons_erase ha), big_cons]
      congr 1
      have sub' : ∀ b ∈ s.erase a, b ∈ l := by
        intro b hb
        rw [List.Nodup.mem_erase_iff ns] at hb
        rcases List.mem_cons.mp (sub b hb.2) with e | e
        · exact absurd e hb.1
        · exact e
      rw [← ih (s.erase a) nl' (ns.erase a) sub']
      apply big_congr
      intro b hb
      have hba : b ≠ a := fun e => nal (e ▸ hb)
      simp [List.Nodup.mem_erase_iff ns, hba]
    · simp only [ha, ite_false]
      rw [unit_left]
      apply ih s nl' ns
      intro b hb
      rcases List.mem_cons.mp (sub b hb) with e | e
      · exact absurd (e ▸ hb) ha
      · exact e

end Charter

/-- Pointwise charter on functions (one Stake per key). -/
instance funCharter {K : Type} {R : Type} [Charter R] : Charter (K → R) where
  join x y := fun k => Charter.join (x k) (y k)
  valid x := ∀ k, Charter.valid (x k)
  empty := fun _ => Charter.empty
  comm x y := funext fun k => Charter.comm (x k) (y k)
  assoc x y z := funext fun k => Charter.assoc (x k) (y k) (z k)
  unit x := funext fun k => Charter.unit (x k)
  valid_part x y h k := Charter.valid_part _ _ (h k)
  valid_empty _ := Charter.valid_empty

/-- Product charter (two independent Stakes). -/
instance prodCharter {A B : Type} [Charter A] [Charter B] : Charter (A × B) where
  join x y := (Charter.join x.1 y.1, Charter.join x.2 y.2)
  valid x := Charter.valid x.1 ∧ Charter.valid x.2
  empty := (Charter.empty, Charter.empty)
  comm x y := by simp [Charter.comm]
  assoc x y z := by simp [Charter.assoc]
  unit x := by simp [Charter.unit]
  valid_part _ _ h := ⟨Charter.valid_part _ _ h.1, Charter.valid_part _ _ h.2⟩
  valid_empty := ⟨Charter.valid_empty, Charter.valid_empty⟩

end Storage
