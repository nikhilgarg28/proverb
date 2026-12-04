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

-- Curried handlers are the compiler's layer. The alternatives model remains an
-- independent characterization of which witnesses and recursive premises exist.
private def curriedLayer (P : Nat × Nat → Prop) (ends : Nat × Nat) : Prop :=
  ∀ goal : Prop, (ends.1 = ends.2 → goal) →
    (∀ middle, (ends.1 < middle ∧ P (middle, ends.2)) → goal) → goal

private theorem curriedMap : MapsProofs curriedLayer := by
  intro P Q map ends h goal same via
  exact h goal same (fun m ⟨step, rest⟩ => via m ⟨step, map _ rest⟩)

private theorem nativeToCurried (P : Nat × Nat → Prop) (ends : Nat × Nat) :
    layer P ends → curriedLayer P ends := by
  intro h goal same via
  exact h.elim same (fun ⟨m, condition⟩ => via m condition)

private theorem curriedToNative (P : Nat × Nat → Prop) (ends : Nat × Nat) :
    curriedLayer P ends → layer P ends :=
  fun h => h _ Or.inl (fun m condition => Or.inr ⟨m, condition⟩)

example (ends : Nat × Nat) : Least curriedLayer ends ↔ Least layer ends :=
  ⟨fun h goal close => h goal (fun i layerProof => close i (curriedToNative _ i layerProof)),
   fun h goal close => h goal (fun i layerProof => close i (nativeToCurried _ i layerProof))⟩

example (ends : Nat × Nat) (h : Least curriedLayer ends) :
    ends.1 = ends.2 ∨ ∃ m, ends.1 < m ∧ Least curriedLayer (m, ends.2) :=
  curriedToNative _ _ (observe curriedMap _ h)

private def higherLayer (P : Nat → Prop) (n : Nat) : Prop :=
  n = 0 ∨ ∀ m, m = n → P m

private theorem higherMap : MapsProofs higherLayer := by
  intro P Q transport n h
  cases h with
  | inl zero => exact .inl zero
  | inr every => exact .inr (fun m eq => transport m (every m eq))

example (n : Nat) (h : Least higherLayer n) :
    n = 0 ∨ ∀ m, m = n → Least higherLayer m :=
  observe higherMap n h
