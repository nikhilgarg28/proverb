/-! Trial for RFC 0217: cells whose borrows hold a permission of their group.

Any number of threads and fibers. `loans g` are the borrows of `Group<g>` that
are open anywhere, each with the cell it opened. A `&` loan opens any cell of
the group, a `&mut` loan opens one, or two different ones where only one is
written (`pair`). `ReadOnly<g>` lends `&Group<g>` for good. -/

namespace Proverb.Machine.CellGroup

inductive Loan
  | read (c : Nat)
  | write (c : Nat)
  /-- One is written while another one is read. -/
  | pair (w r : Nat)

def Loan.reads : Loan → Nat → Prop
  | .read c, x => x = c
  | .write _, _ => False
  | .pair _ r, x => x = r

def Loan.writes : Loan → Nat → Prop
  | .read _, _ => False
  | .write c, x => x = c
  | .pair w _, x => x = w

def Loan.isRead : Loan → Prop
  | .read _ => True
  | _ => False

structure Group where
  /-- Set by `freeze`, which takes `Group<g>` by value. -/
  frozen : Bool
  loans : List Loan

abbrev State := Nat → Group

def set (s : State) (g : Nat) (v : Group) : State := fun x => if x = g then v else s x

inductive Step : State → State → Prop
  | borrow (s g c) (h : ∀ l ∈ (s g).loans, l.isRead) :
      Step s (set s g { s g with loans := .read c :: (s g).loans })
  | borrowMut (s g c) (h : (s g).loans = []) (f : (s g).frozen = false) :
      Step s (set s g { s g with loans := [.write c] })
  | pair (s g w r) (d : w ≠ r) (h : (s g).loans = []) (f : (s g).frozen = false) :
      Step s (set s g { s g with loans := [.pair w r] })
  | close (s g l) (h : List.Sublist l (s g).loans) : Step s (set s g { s g with loans := l })
  /-- Nothing is lent from the key, since it is there by value. -/
  | freeze (s g) (h : (s g).loans = []) : Step s (set s g { frozen := true, loans := [] })
  /-- Waiting and switching to other code change nothing, with loans open. -/
  | wait (s) : Step s s

def Good (v : Group) : Prop :=
  (∀ l ∈ v.loans, l.isRead) ∨
  (v.frozen = false ∧ ((∃ c, v.loans = [.write c]) ∨ ∃ w r, w ≠ r ∧ v.loans = [.pair w r]))

theorem good_step {s t : State} (g : ∀ x, Good (s x)) (st : Step s t) : ∀ x, Good (t x) := by
  have put : ∀ (y : Nat) (v : Group), Good v → ∀ x, Good (set s y v x) := by
    intro y v h x
    by_cases e : x = y
    · simpa [set, e] using h
    · simpa [set, e] using g x
  cases st with
  | borrow y c h =>
    refine put _ _ (.inl ?_)
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · trivial
    · exact h l hl
  | borrowMut y c h f => exact put _ _ (.inr ⟨f, .inl ⟨c, rfl⟩⟩)
  | pair y w r d h f => exact put _ _ (.inr ⟨f, .inr ⟨w, r, d, rfl⟩⟩)
  | close y l h =>
    refine put _ _ ?_
    rcases g y with a | ⟨f, a⟩
    · exact .inl fun m hm => a m (h.subset hm)
    · have one : ∃ q, (s y).loans = [q] := by
        rcases a with ⟨c, e⟩ | ⟨w, r, _, e⟩
        · exact ⟨_, e⟩
        · exact ⟨_, e⟩
      obtain ⟨q, e⟩ := one
      rw [e] at h
      cases h with
      | cons _ h =>
        have := List.sublist_nil.mp h
        subst this
        exact .inl (by simp)
      | cons_cons _ h =>
        have := List.sublist_nil.mp h
        subst this
        refine .inr ⟨f, ?_⟩
        simpa [e] using a
  | freeze y h => exact put _ _ (.inl (by simp))
  | wait => exact g

inductive Steps : State → State → Prop
  | refl (s) : Steps s s
  | tail {s t u} : Steps s t → Step t u → Steps s u

theorem always_good {s : State} (r : Steps (fun _ => ⟨false, []⟩) s) : ∀ x, Good (s x) := by
  generalize e : (fun _ => (⟨false, []⟩ : Group)) = i at r
  induction r with
  | refl => subst e; exact fun _ => .inl (by simp)
  | tail _ st ih => exact good_step ih st

/-- What is written has no other loan on it. -/
theorem no_clash {v : Group} (h : Good v) {pre post : List Loan} {l m : Loan}
    (e : v.loans = pre ++ l :: post) (hm : m ∈ pre ++ post) (c : Nat) :
    l.writes c → ¬ (m.reads c ∨ m.writes c) := by
  intro w
  have hl : l ∈ v.loans := by simp [e]
  rcases h with a | ⟨_, ⟨d, q⟩ | ⟨d, r, _, q⟩⟩
  · have := a l hl
    cases l <;> simp_all [Loan.isRead, Loan.writes]
  all_goals
    rw [q] at e
    have n := congrArg List.length e
    simp at n
    have a : pre = [] := List.length_eq_zero_iff.mp (by omega)
    have b : post = [] := List.length_eq_zero_iff.mp (by omega)
    simp [a, b] at hm

/-- Once a group is frozen, none of its cells is written. -/
theorem frozen_reads {v : Group} (h : Good v) (f : v.frozen = true) :
    ∀ l ∈ v.loans, l.isRead := by
  rcases h with a | ⟨n, _⟩
  · exact a
  · simp [f] at n

theorem stays_frozen {s t : State} (st : Step s t) (g : Nat) (f : (s g).frozen = true) :
    (t g).frozen = true := by
  cases st <;> try exact f
  all_goals
    simp only [set]
    split
    · rename_i e; subst e; first | rfl | exact f
    · exact f

/-- If `freeze` only took `&Group<g>`, a write could follow while a reader
counts on the table staying as it is. -/
example : ∃ s t, Step s t ∧ (s 0).frozen = true ∧ ¬ Good ⟨true, .write 1 :: (t 0).loans⟩ :=
  ⟨fun _ => ⟨true, []⟩, _, .borrow _ 0 1 (by simp), rfl, by simp [Good, set, Loan.isRead]⟩

end Proverb.Machine.CellGroup
