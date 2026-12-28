import Reference.Validity.SpecializeCases

/-! A concrete interpretation for fact-at-a-value. Every carrier
element has a numeric projection and each natural has a representative.
The function interpreting the free local is arbitrary. -/
namespace Reference.Validity.SpecializeModel
open StrategyGoal StrategySpecialize SpecializeCases

-- spec: logic.strategy.steps logic.prop.forall
structure Value where
  number : Nat := 0
  predicate : Prop := False
  fn : Nat → Nat := fun _ => 0

-- spec: logic.strategy.steps logic.prop.forall
def model (f : Nat → Nat) : Meaning Value where
  atom
    | .number n => {number := n.toNat}
    | .ref 1 => {fn := f}
    | _ => {}
  pair
    | .call,a,b => {number := a.fn b.number}
    | .same,a,b => {predicate := a.number = b.number}
    | _,_,_ => {}
  fork _ _ _ _ := {}
  bind _ p := {predicate := ∀ v, (p v).predicate}
  base := {}
  holds := Value.predicate
  member _ _ := True
  universal _ _ := ⟨fun h v _ => h v,fun h v => h v trivial⟩

-- spec: logic.strategy.steps logic.prop.forall
theorem quantified (f : Nat → Nat) :
    (model f).holds (value (model f) all.proposition) ↔ ∀ i, f i = 0 := by
  change (∀ v : Value, f v.number = 0) ↔ _
  exact ⟨fun h n => h {number := n},fun h v => h v.number⟩

-- spec: logic.strategy.steps logic.prop.forall
theorem at_three (f : Nat → Nat) (h : ∀ i, f i = 0) :
    (model f).holds (value (model f) (zeroAt (num 3))) ∧ f 3 = 0 := by
  have safe : ∀ i d p a, all.proposition = .pair (.bind (some i)) d p →
      numbers.typed d three a → SpecializeTerm.Fresh i a [] p := by
    intro i d p a eq typed
    have read := (numbers.checked ..).mpr typed
    simp [all] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    have same : num 3 = a := Option.some.inj read
    subst a
    simp [SpecializeTerm.Fresh,zeroAt,num,ref]
  have yes := sound numbers (model f) (fun _ _ _ _ => trivial) 4 all three
    ⟨4,zeroAt (num 3)⟩ safe ((quantified f).mpr h) rfl
  exact ⟨yes,yes⟩

-- spec: logic.strategy.steps logic.prop.forall
theorem missing :
    ¬ (model id).holds (value (model id) all.proposition) ∧
    ¬ (model id).holds (value (model id) (zeroAt (num 3))) := by
  rw [quantified]
  exact ⟨fun h => Nat.noConfusion (h 3),fun h => Nat.noConfusion (show 3 = 0 from h)⟩

end Reference.Validity.SpecializeModel
