import Reference.Validity.SepHoles

/-! Indexing after type resolution and the individual bounds
checks. For accessor calls the receiver is the place held, even
when the values returned by the two calls would be different. -/
namespace Reference.Validity.SepIndex
open SepPath SepPair SepPlan

-- spec: values.exclusive.elements
inductive Kind where
  | array | slice | accessor

-- spec: values.exclusive.elements
def element (p : Place) (i : Nat) : Place := ⟨p.root,p.path ++ [.elem i]⟩

-- spec: values.exclusive.elements
def held (p : Place) (i : Nat) : Kind → Use
  | .array | .slice => ⟨element p i,.write⟩
  | .accessor => ⟨p,.write⟩

-- spec: values.exclusive.elements
def swap (p : Place) (k : Kind) (i j : Nat) : List Pair := [(held p i k,held p j k)]

variable (s : SepHoles.Solver) (p : Place)

-- spec: core.check.apart values.exclusive.elements values.exclusive
theorem same (x : Place) :
    (SepHoles.stage s).check [(⟨x,.write⟩,⟨x,.write⟩)] = .error (.inl ()) := by
  apply (SepHoles.conflict ..).mpr
  rintro ⟨_,h⟩
  cases h with
  | cons a _ =>
    apply SepPair.stage.exclusive a
    apply (Stage.errors ..).mp
    exact SepPair.conflict rfl (.inl ⟨[],(List.append_nil _).symm⟩) (by intro m; cases m.1)

-- spec: core.check.apart values.exclusive.elements
theorem accessor (i j : Nat) :
    (SepHoles.stage s).check (swap p .accessor i j) = .error (.inl ()) :=
  same s p

-- spec: core.check.apart values.exclusive.elements
theorem identical (k : Kind) (i : Nat) :
    (SepHoles.stage s).check (swap p k i i) = .error (.inl ()) := by
  cases k <;> exact same s _

-- spec: core.check.apart values.exclusive.elements elab.element
theorem demand {i j : Nat} (ne : i ≠ j) :
    Demands [(⟨element p i,.write⟩,⟨element p j,.write⟩)] [.different i j] :=
  .cons ((Stage.accepts ..).mp (SepPair.elements p.root p.path [] [] ne)) .nil

-- spec: core.check.apart values.exclusive.elements elab.element
theorem builtin (k : Kind) (h : k = .array ∨ k = .slice) (i j : Nat) (ts : List Nat) :
    (SepHoles.stage s).check (swap p k i j) = .ok ts ↔
      i ≠ j ∧ ∃ t, s.valid (.different i j) t ∧ ts = [t] := by
  by_cases eq : i = j
  · cases eq
    rw [identical]
    simp
  have a : Demands (swap p k i j) [.different i j] := by
    rcases h with rfl|rfl <;> exact demand p eq
  rw [SepHoles.accepted]
  constructor
  · rintro ⟨_,b,c⟩
    cases SepPlan.stage.unique a b
    cases c with
    | cons t rest => cases rest; exact ⟨eq,_,t,rfl⟩
  · rintro ⟨_,_,valid,rfl⟩; exact ⟨_,a,.cons valid .nil⟩

-- spec: core.check.apart values.exclusive.elements elab.element
theorem unavailable (k : Kind) (h : k = .array ∨ k = .slice) (ne : i ≠ j) :
    (SepHoles.stage s).check (swap p k i j) = .error (.inr ()) ↔
      ¬∃ t, s.valid (.different i j) t := by
  have a : Demands (swap p k i j) [.different i j] := by
    rcases h with rfl|rfl <;> exact demand p ne
  rw [SepHoles.unsolved]
  constructor
  · rintro ⟨_,b,c⟩ ⟨_,valid⟩
    cases SepPlan.stage.unique a b
    exact c ⟨_,.cons valid .nil⟩
  · intro bad
    refine ⟨_,a,?_⟩
    rintro ⟨_,c⟩
    cases c with | cons t _ => exact bad ⟨_,t⟩

end Reference.Validity.SepIndex
