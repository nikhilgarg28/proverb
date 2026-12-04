import Proverb.PropositionFixedPoint
open Proverb.PropositionFixedPoint

private def layer (reach : Nat × Nat → Prop) (ends : Nat × Nat) : Prop :=
  ends.1 = ends.2 ∨ ∃ middle, ends.1 < middle ∧ reach (middle, ends.2)

private theorem mapLayer : MapsProofs layer := by
  intro P Q transport ends h
  rcases h with eq | ⟨middle, step, rest⟩
  · exact Or.inl eq
  · exact Or.inr ⟨middle, step, transport (middle, ends.2) rest⟩

private theorem via : Least layer (0, 1) :=
  roll mapLayer (0, 1) (Or.inr ⟨1, by decide, roll mapLayer (1, 1) (Or.inl rfl)⟩)

example : 0 = 1 ∨ ∃ middle, 0 < middle ∧ Least layer (middle, 1) :=
  (layerIff mapLayer (0, 1)).1 via

-- Elimination from the observed layer cannot extract an existential witness.
example : Nat := by
  fail_if_success exact match observe mapLayer (0, 1) via with
    | .inl _ => 0
    | .inr ⟨middle, _, _⟩ => middle
  exact 0

private def negative (P : Nat → Prop) (n : Nat) : Prop := P n → False

example : ¬ MapsProofs negative := by
  intro map
  have transform : Entails (fun _ : Nat => False) (fun _ : Nat => True) :=
    fun _ impossible => False.elim impossible
  exact map transform 0 (fun impossible => impossible) True.intro
