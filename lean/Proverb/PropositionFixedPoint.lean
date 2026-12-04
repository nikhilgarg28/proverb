import Lean

namespace Proverb.PropositionFixedPoint

abbrev Family (Index : Type u) := Index → Prop

def Entails {Index : Type u} (P Q : Family Index) : Prop := ∀ i, P i → Q i

/-- A positive layer can carry a proof transformation through its arms.
Compiler admission must still check strict positivity syntactically. -/
def MapsProofs {Index : Type u} (layer : Family Index → Family Index) : Prop :=
  ∀ {P Q}, Entails P Q → Entails (layer P) (layer Q)

/-- The family common to every family closed under the given layer. -/
def Least {Index : Type u} (layer : Family Index → Family Index) (i : Index) : Prop :=
  ∀ goal, Entails (layer goal) goal → goal i

/-- Its construction closes it under exactly one layer. -/
theorem roll {Index : Type u} {layer : Family Index → Family Index}
    (map : MapsProofs layer) : Entails (layer (Least layer)) (Least layer) := by
  intro i occurrence goal close
  exact close i (map (fun _ h => h goal close) i occurrence)

/-- An explicit one-layer observation, using the same family below the layer. -/
theorem observe {Index : Type u} {layer : Family Index → Family Index}
    (map : MapsProofs layer) : Entails (Least layer) (layer (Least layer)) := by
  intro i h
  exact h (layer (Least layer)) (map (roll map))

theorem layerIff {Index : Type u} {layer : Family Index → Family Index}
    (map : MapsProofs layer) (i : Index) : Least layer i ↔ layer (Least layer) i :=
  ⟨observe map i, roll map i⟩

end Proverb.PropositionFixedPoint
