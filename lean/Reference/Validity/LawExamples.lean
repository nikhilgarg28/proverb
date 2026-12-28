import Reference.Validity.LawProgram
import Reference.Validity.OverrideCases

/-! Exercise admission and use together. Proof terms are checked by
Lean, exactly at the proposition obtained from the signature. -/
namespace Reference.Validity.LawExamples
open LawApply LawMeaning LawDictionary LawInstall OverrideCases WitnessRoute
open LawCases (job arg)

-- spec: gen.trait.laws
def p : Stage (Nat × Unit) Unit Unit := CheckedCases.gate fun _ => true

-- spec: gen.trait.laws
def reflexivity : Telescope Nat Unit Prop := .binder () fun n => .conclusion (n = n)

-- spec: gen.trait.laws
theorem term : Proves (accepts p) id reflexivity := fun _ _ => rfl

-- spec: gen.trait.laws
def requiredLaw : Input (accepts p) (id : Prop → Prop) :=
  ⟨3,1,reflexivity,⟨reflexive,none,some ⟨job 3 1,reflexive,.proved term⟩⟩,rfl⟩

-- spec: gen.trait.laws gen.trait.default
def inherited : Input (accepts p) (id : Prop → Prop) :=
  ⟨3,2,reflexivity,⟨reflexive,some (job 0 2,⟨term⟩),none⟩,rfl⟩

-- spec: gen.trait.laws
def noneAvailable : Table := fun _ _ => none

-- spec: gen.trait.laws
theorem no_laws :
    review (accepts p) (id : Prop → Prop) [] = .ok [] := rfl

-- spec: gen.trait.laws core.check.generic-logic
theorem direct (n : Nat) :
    (LawProgram.stage p 1 [n] noneAvailable [3] arg id).check [requiredLaw] =
      .ok ([⟨3,1,reflexivity,.defined (job 3 1) ()⟩],⟨3,1,[n],n = n⟩) := rfl

-- spec: gen.trait.laws gen.trait.default
theorem forwarded (n : Nat) :
    (LawProgram.stage p 2 [n] noneAvailable [3] arg id).check [requiredLaw,inherited] =
      .ok ([⟨3,1,reflexivity,.defined (job 3 1) ()⟩,⟨3,2,reflexivity,.inherited (job 0 2)⟩],
        ⟨3,2,[n],n = n⟩) := rfl

-- spec: gen.trait.laws gen.trait.default.override
theorem override_failures :
    install (C := Proves (accepts p) id reflexivity)
      ⟨reflexive,some (job 0 2,⟨term⟩),some ⟨job 3 2,reflexive,.invalid⟩⟩ = .error (.body ()) ∧
    install (C := Proves (accepts p) id reflexivity)
      ⟨reflexive,none,some ⟨job 3 1,runtime,.proved term⟩⟩ = .error .mismatch := ⟨rfl,rfl⟩

-- spec: gen.trait.laws
def impossible : Telescope Nat Unit Prop := .binder () fun n => .conclusion (n = n + 1)

-- spec: gen.trait.laws
theorem false_claim : ¬ Proves (accepts p) id impossible :=
  counterexample _ _ _ [0] (0 = 1) (.next rfl .done) (Nat.zero_ne_add_one 0)

-- spec: gen.trait.laws core.check.generic-logic
theorem unused_false (bad : Input (accepts p) (id : Prop → Prop))
    (same : bad.signature = impossible) (unrelated : List (Input (accepts p) (id : Prop → Prop))) :
    (LawProgram.stage p 1 [42] noneAvailable [3] arg id).check
      (requiredLaw :: unrelated ++ [bad]) = .error (.inl ()) :=
  LawProgram.unused_law _ _ _ _ _ _ _ _ bad (by simp) (same.symm ▸ false_claim)

end Reference.Validity.LawExamples
