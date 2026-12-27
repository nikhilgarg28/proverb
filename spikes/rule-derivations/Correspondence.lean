import BranchSemantics

namespace Ground.Branch
variable {n : Nat} {k : Kinds n} {s t : State n} {p : Block n} {f : Effect n}

-- A source program has a complete meaning and no live linear obligations.
-- This statement mentions neither the algorithm nor its output language.
def Legal (k : Kinds n) (p : Block n) : Prop :=
  ∃ t f, Meaning k (empty n) p t f ∧ clearable k (live t)

theorem lowerable (h : Meaning k s p t f) : ∃ c, Valid k s p ⟨t,c⟩ := by
  induction h with
  | act h => exact ⟨_, .act h⟩
  | seq _ _ a b =>
    obtain ⟨_, x⟩ := a
    obtain ⟨_, y⟩ := b
    exact ⟨_, .seq x y⟩
  | branch _ _ j a b =>
    obtain ⟨_, x⟩ := a
    obtain ⟨_, y⟩ := b
    exact ⟨_, .branch x y j⟩

theorem acceptance : (∃ c, (compile k).check p = .ok c) ↔ Legal k p := by
  constructor
  · rintro ⟨_, ok⟩
    obtain ⟨_,t,f,sem,fin,_⟩ := throughErasure ok
    exact ⟨t,f,sem,fin⟩
  · rintro ⟨t,f,sem,fin⟩
    obtain ⟨c,valid⟩ := lowerable sem
    exact ⟨_, ((compile k).accepts ..).mpr ⟨⟨t,c⟩, valid, fin, rfl⟩⟩

theorem rejection : (∃ e, (compile k).check p = .error e) ↔ ¬Legal k p := by
  rw [← acceptance]
  cases (compile k).check p <;> simp

end Ground.Branch
