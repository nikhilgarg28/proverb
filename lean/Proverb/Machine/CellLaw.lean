/-! Trial for RFC 0217: which types may be the key `K` of `RefCell<K, T>`.

`pool` holds every permission that exists, each at a number of its own, and
`Compat` says which may exist side by side. The law of a key type is that two
of its values never may. A cell opens with the permissions that are of its key
type (`opens c`), and nothing else is known of them: users can write them. -/

namespace Proverb.Machine.CellLaw

inductive Mode | shared | excl
deriving DecidableEq

structure Loan where
  key : Nat
  cell : Nat
  mode : Mode

structure State (R : Type) where
  pool : Nat → Option R
  loans : List Loan

variable {R : Type} (Compat : R → R → Prop) (opens : Nat → R → Prop)

def Valid (p : Nat → Option R) : Prop :=
  ∀ i j a b, i ≠ j → p i = some a → p j = some b → Compat a b

inductive Step : State R → State R → Prop
  | borrow (s k c r) (h : s.pool k = some r) (o : opens c r)
      (free : ∀ l ∈ s.loans, l.key = k → l.mode = .shared) :
      Step s { s with loans := ⟨k, c, .shared⟩ :: s.loans }
  | borrowMut (s k c r) (h : s.pool k = some r) (o : opens c r)
      (free : ∀ l ∈ s.loans, l.key ≠ k) :
      Step s { s with loans := ⟨k, c, .excl⟩ :: s.loans }
  | close (s l) (h : List.Sublist l s.loans) : Step s { s with loans := l }
  /-- Anything else: permissions are made, used up, split or handed over, on
  any thread. One that is lent stays, and what exists stays compatible. -/
  | other (s p) (v : Valid Compat p) (kept : ∀ l ∈ s.loans, p l.key = s.pool l.key) :
      Step s { s with pool := p }

def Good (s : State R) : Prop :=
  Valid Compat s.pool ∧
  (∀ l ∈ s.loans, ∃ r, s.pool l.key = some r ∧ opens l.cell r) ∧
  s.loans.Pairwise fun l m => l.key = m.key → l.mode = .shared ∧ m.mode = .shared

theorem good_step {s t : State R} (g : Good Compat opens s) (st : Step Compat opens s t) :
    Good Compat opens t := by
  obtain ⟨v, o, p⟩ := g
  cases st with
  | borrow k c r h q free =>
    refine ⟨v, ?_, List.pairwise_cons.mpr ⟨fun m hm e => ⟨rfl, free m hm e.symm⟩, p⟩⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨r, h, q⟩
    · exact o l hl
  | borrowMut k c r h q free =>
    refine ⟨v, ?_, List.pairwise_cons.mpr ⟨fun m hm e => absurd e.symm (free m hm), p⟩⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨r, h, q⟩
    · exact o l hl
  | close l h => exact ⟨v, fun m hm => o m (h.subset hm), p.sublist h⟩
  | other q w kept =>
    refine ⟨w, fun l hl => ?_, p⟩
    obtain ⟨r, e, x⟩ := o l hl
    exact ⟨r, (kept l hl).trans e, x⟩

inductive Steps : State R → State R → Prop
  | refl (s) : Steps s s
  | tail {s t u} : Steps s t → Step Compat opens t u → Steps s u

/-- With the law, no cell is borrowed with `&mut` beside another borrow. -/
theorem no_clash (law : ∀ c a b, opens c a → opens c b → ¬ Compat a b)
    {p : Nat → Option R} {s : State R} (v : Valid Compat p)
    (r : Steps Compat opens ⟨p, []⟩ s) :
    s.loans.Pairwise fun l m => l.cell = m.cell → l.mode = .shared ∧ m.mode = .shared := by
  have g : Good Compat opens s := by
    generalize e : State.mk p [] = i at r
    induction r with
    | refl => subst e; exact ⟨v, by simp, .nil⟩
    | tail _ st ih => exact good_step Compat opens ih st
  obtain ⟨v, o, q⟩ := g
  refine q.imp_of_mem ?_
  intro l m hl hm h same
  by_cases e : l.key = m.key
  · exact h e
  · obtain ⟨a, ea, oa⟩ := o l hl
    obtain ⟨b, eb, ob⟩ := o m hm
    exact absurd (v _ _ a b e ea eb) (law _ a b oa (same ▸ ob))

/-- `Group<g>`: one for each `g`. A user's type around it has the law for the
same reason; one that hides `g` does not (`hides`). -/
def GroupOk (a b : Nat) : Prop := a ≠ b

example (home : Nat → Nat) (c a b : Nat) : a = home c → b = home c → ¬ GroupOk a b :=
  fun x y n => n (x.trans y.symm)

example : ∃ a b : Nat, GroupOk a b ∧ (fun _ => True) a ∧ (fun _ => True) b :=
  ⟨0, 1, by simp [GroupOk], trivial, trivial⟩

/-- `Local`: one for each thread. Two exist, but a cell stays on its thread,
so what opens it is the `Local` of that thread. -/
example (home : Nat → Nat) (c : Nat) (a b : Nat × Unit) :
    a.1 = home c → b.1 = home c → ¬ (fun x y : Nat × Unit => x.1 ≠ y.1) a b :=
  fun x y n => n (x.trans y.symm)

end Proverb.Machine.CellLaw
