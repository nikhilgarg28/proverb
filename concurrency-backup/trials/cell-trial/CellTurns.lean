/-! Trial for RFC 0217: may a `Suspend` stand in for the count of a `RefCell`?

One thread with any number of fibers, each with a `Suspend` of its own. A
`borrow()` holds `&Suspend` and a `borrow_mut()` holds `&mut Suspend` of the
fiber that runs. A fiber can only wait with its whole `Suspend`, and only then
does another one run. `open_` lists the borrows of cells that are open. -/

namespace Proverb.Machine.CellTurns

inductive Mode | shared | excl
deriving DecidableEq

structure Borrow where
  fiber : Nat
  cell : Nat
  mode : Mode

structure State where
  runs : Nat
  open_ : List Borrow

/-- The part of the fiber's `Suspend` that is lent. -/
def lent (s : State) (f : Nat) : List Borrow := s.open_.filter (·.fiber = f)

inductive Step : State → State → Prop
  /-- `&Suspend` can be lent while no `&mut` is out. -/
  | borrow (s c) (h : ∀ b ∈ lent s s.runs, b.mode = .shared) :
      Step s { s with open_ := ⟨s.runs, c, .shared⟩ :: s.open_ }
  /-- `&mut Suspend` can be lent while nothing is out. -/
  | borrowMut (s c) (h : lent s s.runs = []) :
      Step s { s with open_ := ⟨s.runs, c, .excl⟩ :: s.open_ }
  /-- A block ends. -/
  | close (s l) (h : l.Sublist s.open_) : Step s { s with open_ := l }
  /-- A wait takes the whole `Suspend`; then any fiber may run, a new one too. -/
  | wait (s g) (h : lent s s.runs = []) : Step s { s with runs := g }

/-- All open borrows are the running fiber's, and all are shared or there is one. -/
def Good (s : State) : Prop :=
  (∀ b ∈ s.open_, b.fiber = s.runs) ∧
  ((∀ b ∈ s.open_, b.mode = .shared) ∨ ∃ b, s.open_ = [b])

theorem lent_all {s : State} (h : ∀ b ∈ s.open_, b.fiber = s.runs) : lent s s.runs = s.open_ := by
  unfold lent
  exact List.filter_eq_self.mpr (fun b hb => by simp [h b hb])

theorem good_step {s t : State} (g : Good s) (st : Step s t) : Good t := by
  obtain ⟨own, one⟩ := g
  have all := lent_all own
  cases st with
  | borrow c h =>
    rw [all] at h
    refine ⟨?_, .inl ?_⟩
    · intro b hb; rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact own b hb
    · intro b hb; rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact h b hb
  | borrowMut c h =>
    rw [all] at h
    refine ⟨?_, .inr ⟨⟨s.runs, c, .excl⟩, by simp [h]⟩⟩
    intro b hb; simp [h] at hb; subst hb; rfl
  | close l h =>
    refine ⟨fun b hb => own b (h.subset hb), ?_⟩
    rcases one with a | ⟨b, e⟩
    · exact .inl (fun b hb => a b (h.subset hb))
    · change l.Sublist s.open_ at h
      rw [e] at h
      cases l with
      | nil => exact .inl (by simp)
      | cons x xs =>
        have n := h.length_le
        simp at n
        subst n
        exact .inr ⟨x, rfl⟩
  | wait g h =>
    rw [all] at h
    exact ⟨by simp [h], .inl (by simp [h])⟩

inductive Steps : State → State → Prop
  | refl (s) : Steps s s
  | tail {s t u} : Steps s t → Step t u → Steps s u

/-- From the start, no exclusive borrow of a cell is ever open beside another. -/
theorem no_clash {s : State} {f : Nat} (r : Steps ⟨f, []⟩ s) :
    (∀ b ∈ s.open_, b.mode = .shared) ∨ ∃ b, s.open_ = [b] := by
  have : Good s := by
    generalize e : State.mk f [] = i at r
    induction r with
    | refl => subst e; exact ⟨by simp, .inl (by simp)⟩
    | tail _ st ih => exact good_step ih st
  exact this.2

/-- If one fiber could use two `Suspend`s, it would fail: a callback that is
given a new one while the first is lent. -/
example : ∃ s : State, s.open_ = [⟨1, 0, .excl⟩, ⟨0, 0, .shared⟩] ∧ ¬ Good s :=
  ⟨⟨1, _⟩, rfl, fun h => by have := h.1 ⟨0, 0, .shared⟩ (by simp); simp at this⟩

end Proverb.Machine.CellTurns
