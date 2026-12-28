import Reference.Validity.ContractExamples

/-! Earlier proof facts survive renaming. An ordinary requirement
is available at its declared arguments only. The countermodels use
identity as key and numeric order as below. They suffice to refute
the stronger generic conclusions even with a reflexivity witness. -/
namespace Reference.Validity.ContractRequirements
open ContractAlign ContractSyntax ContractExamples

-- spec: gen.trait.contract
def key (x : Term) := Term.app (.rigid (.name 9)) x

-- spec: gen.trait.contract
def eq (x y : Term) := app2 1 (key x) (key y)

-- spec: gen.trait.contract
def readAt (x r : Nat) (need : Option Term) : Schema :=
  let conditions : List ContractSyntax.Field := match need with
    | some t => [⟨.need 0,.part t⟩]
    | none => []
  ⟨.runtime,[x,r],[],[],[],
    [⟨.parameter 0,.part (ty 32)⟩] ++ conditions ++
    [⟨.output 1,.part (ty 32)⟩,⟨.gives,.part (eq (.bound r) (.rigid (.number 42)))⟩]⟩

-- spec: gen.trait.contract
def fortyTwo := Term.rigid (.number 42)

-- spec: gen.trait.contract
def declared := readAt 0 1 (some (eq (.bound 0) fortyTwo))

-- spec: gen.trait.contract
def candidate := readAt 10 11 (some (eq (.bound 10) fortyTwo))

-- spec: gen.trait.contract
theorem renamed :
    accepted env declared candidate = true ∧
    accepted env declared declared = true ∧
    result env declared (readAt 10 11 (some (eq fortyTwo (.bound 10)))) = .error .mismatch ∧
    result env declared (readAt 10 11 (some (eq (.bound 10) (.rigid (.number 41))))) =
      .error .mismatch ∧
    result env declared (readAt 10 11 none) = .error .mismatch :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.contract
def needs (n : Nat) : EquationPattern.Expr :=
  EquationCases.call 1 (.app (.leaf (.name 9)) (localAt n))
    (.app (.leaf (.name 9)) (.leaf (.number 42)))

-- spec: gen.trait.contract
def facts : List SignatureCall.Binding :=
  [⟨.parameter 0,OverrideCases.u32⟩,⟨.need 0,needs 0⟩,
    ⟨.output 1,OverrideCases.u32⟩,⟨.gives,needs 1⟩]

-- spec: gen.trait.contract
theorem requests :
    result env declared candidate = .ok (facts,facts) ∧
    (∀ k : Nat → Nat, k 42 = k 42) ∧ ¬ (∀ k : Nat → Nat, k 41 = k 42) :=
  ⟨rfl,fun _ => rfl,fun h => (by decide : (41 : Nat) ≠ 42) (h id)⟩

-- spec: gen.trait.contract gen.trait.contract.restate
theorem body :
    result env declared candidate = .ok (facts,facts) ∧
    ¬ (∀ (k : Nat → Nat) (x : Nat), k x = k 42 → k 41 = k 42) ∧
    ¬ (∀ x : Nat, 0 = x) :=
  ⟨rfl,fun h => (by decide : (41 : Nat) ≠ 42) (h id 42 rfl),
    fun h => Nat.noConfusion (h 1)⟩

-- spec: gen.trait.contract
theorem witness :
    let predicate := fun a b => app2 17 (.bound a) (.bound b)
    let d := basic 0 1 .self (.part (predicate 0 1))
    let w := basic 5 6 (ty 32) (.part (predicate 5 6))
    accepted env d w = true ∧
    (∀ (below : Nat → Nat → Prop), (∀ x, below x x) → below 42 42) ∧
    ¬ (∀ (below : Nat → Nat → Prop), (∀ x, below x x) → below 42 0) :=
  ⟨rfl,fun _ refl => refl 42,fun h => (by decide : ¬ (42 : Nat) ≤ 0) (h (· ≤ ·) Nat.le_refl)⟩

-- spec: gen.trait.contract
theorem receiver :
    let d := {declared with modes := [ty 6]}
    accepted env d {candidate with modes := [ty 6]} = true ∧
    ¬ (∀ a b : Bool, (if a then true else b) = true → a = true → b = true) :=
  ⟨rfl,fun h => Bool.noConfusion (h true false rfl rfl)⟩

-- spec: gen.trait.contract gen.trait.contract.restate
theorem independent :
    let query := fun h => app2 h (.bound 2) (.bound 3)
    let d := basic 2 3 .self (.part (query 11))
    accepted env d d = true ∧
    result env d (basic 2 3 .self (.part (query 12))) = .error .mismatch ∧
    result env d (basic 2 3 .self (.part (app2 11 (.bound 2) (.rigid (.localId 3))))) =
      .error .mismatch := ⟨rfl,rfl,rfl⟩

end Reference.Validity.ContractRequirements
