/-! Trial for RFC 0217: a `RefCell` whose borrows hold a permission of the thread.

`borrow` holds `&Local` and `borrow_mut` holds `&mut Local`, whatever the cell.
Everything here is one thread. `code` is what runs: the thread's own code or a
fiber. All schedulers' fibers, nested ones too, are just fibers. `inC` counts
the C functions that are being run and may call Proverb back. -/

namespace Proverb.Machine.CellLocal

inductive Mode | shared | excl
deriving DecidableEq

inductive Code | thread | fiber (n : Nat)
deriving DecidableEq

structure State where
  code : Code
  /-- The borrows that are open, of any cell of the thread. -/
  open_ : List Mode

inductive Step : State → State → Prop
  | borrow (s) (h : ∀ m ∈ s.open_, m = .shared) :
      Step s { s with open_ := .shared :: s.open_ }
  | borrowMut (s) (h : s.open_ = []) : Step s { s with open_ := [.excl] }
  | close (s l) (h : l.Sublist s.open_) : Step s { s with open_ := l }
  /-- The thread's own code waits: the whole thread stops, borrows stay open. -/
  | threadWait (s) (h : s.code = .thread) : Step s s
  /-- `fiber::run` holds the thread's `&mut Local`. -/
  | run (s n) (h : s.code = .thread) (e : s.open_ = []) : Step s { s with code := .fiber n }
  /-- A fiber waits or ends, with its `Local` block closed; anything may go on. -/
  | switch (s c) (n) (h : s.code = .fiber n) (e : s.open_ = []) : Step s { s with code := c }

def Good (s : State) : Prop := (∀ m ∈ s.open_, m = .shared) ∨ s.open_ = [.excl]

theorem good_step {s t : State} (g : Good s) (st : Step s t) : Good t := by
  cases st with
  | borrow h =>
    refine .inl ?_
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · exact h m hm
  | borrowMut h => exact .inr rfl
  | close l h =>
    rcases g with a | e
    · exact .inl (fun m hm => a m (h.subset hm))
    · change l.Sublist s.open_ at h
      rw [e] at h
      cases l with
      | nil => exact .inl (by simp)
      | cons x xs =>
        have n := h.length_le
        simp at n
        subst n
        have hx := h.subset (List.mem_singleton.mpr rfl)
        simp at hx
        subst hx
        exact .inr rfl
  | threadWait h => exact g
  | run n h e => exact .inl (by simp [e])
  | switch c n h e => exact .inl (by simp [e])

inductive Steps : State → State → Prop
  | refl (s) : Steps s s
  | tail {s t u} : Steps s t → Step t u → Steps s u

theorem no_clash {s : State} (r : Steps ⟨.thread, []⟩ s) : Good s := by
  generalize e : State.mk .thread [] = i at r
  induction r with
  | refl => subst e; exact .inl (by simp)
  | tail _ st ih => exact good_step ih st

/-- `fiber::run` that doesn't ask for the thread's `Local`, or a C function that
calls Proverb back while a borrow is open, gives new code a second `Local`.
Its first borrow then clashes with the open one. -/
inductive Loose : State → State → Prop
  | step {s t} : Step s t → Loose s t
  | second (s c) : Loose s { s with code := c }
  | fresh (s m) : Loose s { s with open_ := m :: s.open_ }

example : ∃ s t u, Step ⟨.thread, []⟩ s ∧ Loose s t ∧ Loose t u ∧ ¬ Good u :=
  ⟨_, _, _, .borrow _ (by simp), .second _ (.fiber 0), .fresh _ .excl, by simp [Good]⟩

/-! The other form: `Local` comes only from a block over the running code's
`&mut Suspend`, or over the `&mut Locked` of a lock that holds the `Suspend`.
Threads and fibers are then alike. -/

structure One where
  runs : Nat
  locked : Bool
  open_ : List Mode

inductive OneStep : One → One → Prop
  | borrow (s) (h : ∀ m ∈ s.open_, m = .shared) :
      OneStep s { s with open_ := .shared :: s.open_ }
  | borrowMut (s) (h : s.open_ = []) : OneStep s { s with open_ := [.excl] }
  | close (s l) (h : l.Sublist s.open_) : OneStep s { s with open_ := l }
  /-- Taking a lock may wait, so another fiber may run first. -/
  | lock (s) (h : s.locked = false) (e : s.open_ = []) : OneStep s { s with locked := true }
  | unlock (s) (e : s.open_ = []) : OneStep s { s with locked := false }
  | wait (s n) (h : s.locked = false) (e : s.open_ = []) : OneStep s { s with runs := n }

def OneGood (s : One) : Prop := Good ⟨.thread, s.open_⟩

theorem one_step {s t : One} (g : OneGood s) (st : OneStep s t) : OneGood t := by
  cases st with
  | borrow h => exact good_step g (.borrow _ h)
  | borrowMut h => exact good_step g (.borrowMut _ h)
  | close l h => exact good_step g (.close _ l h)
  | lock h e => exact g
  | unlock e => exact g
  | wait n h e => exact g

end Proverb.Machine.CellLocal
