import Reference.Validity.ContractExamples

/-! Restatement of shows inside DerefMut. 2 is the selected Deref
implementation of the same type. 4 is the current implementation.
The two clauses talk about distinct versions of the handle and result. -/
namespace Reference.Validity.RestateExamples
open ContractAlign ContractSyntax ContractExamples ContractPair
open EquationPattern
open SignatureExamples (atMember)
open EquationCases (binary)

-- spec: gen.trait.contract.restate
def source (id : Nat) (s : SignatureCall.Site) (t : Expr := .leaf (.typeName 32)) :
    Environment :=
  {env with providers := fun i => if s.id = i then some ⟨id,t,s⟩ else none}

-- spec: gen.trait.contract.restate
def shows := atMember 17 ⟨4,2,.direct,
  binary 1 (.slot 1) (.app (.leaf (.name 5)) (.slot 0))⟩

-- spec: gen.trait.contract.restate
def snap (final : Bool) (i : Nat) : Term :=
  .app (.rigid (.form 7)) (if final then .app (.rigid (.form 8)) (.bound i) else .bound i)

-- spec: gen.trait.contract.restate
def call (x y : Term) := app2 17 x y

-- spec: gen.trait.contract.restate
def inlineBody (x y : Term) := app2 1 y (.app (.rigid (.name 5)) x)

-- spec: gen.trait.contract.restate
def relation (a b : Written) : Schema :=
  ⟨.runtime,[21,22],[ty 2],[],[],[⟨.parameter 0,.part .self⟩,
    ⟨.output 1,.part (ty 32)⟩,⟨.gives,a⟩,⟨.gives,b⟩]⟩

-- spec: gen.trait.contract.restate
def both (spell : Term → Term → Written) (after : Bool := true) :=
  relation (spell (snap false 21) (snap false 22)) (spell (snap after 21) (snap true 22))

-- spec: gen.trait.contract.restate
def declaration := both fun x y => .part (call x y)

-- spec: gen.trait.contract.restate
def explicitAt (x y : Term) := Written.opening shows (.part (call x y))

-- spec: gen.trait.contract.restate
def spelled := both fun x y => .part (inlineBody x y)

-- spec: gen.trait.contract.restate
theorem permitted :
    let e := source 2 shows
    accepted e declaration spelled = true ∧
    accepted e declaration (both explicitAt) = true ∧
    result e declaration spelled = result e declaration (both explicitAt) ∧
    accepted (source 4 shows) declaration spelled = true ∧
    result e declaration (both explicitAt false) = .error .mismatch :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.contract.restate
theorem foreign :
    result (source 9 shows) declaration spelled = .error .mismatch ∧
    result (source 2 shows (.leaf (.typeName 64))) declaration spelled = .error .mismatch ∧
    result {source 2 shows with supers := []} declaration spelled = .error .mismatch ∧
    result env declaration spelled = .error .mismatch ∧
    accepted env declaration declaration = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.contract.restate
theorem mixed :
    let w := relation (.part (call (snap false 21) (snap false 22)))
      (.part (inlineBody (snap true 21) (snap true 22)))
    accepted (source 2 shows) declaration w = true ∧
    result env declaration w = .error .mismatch := ⟨rfl,rfl⟩

-- spec: gen.trait.contract.restate
theorem operator :
    let s := basic 21 22 .self (.part (call (.bound 21) (.bound 22)))
    let w := basic 21 22 .self (explicitAt (.bound 21) (.bound 22))
    accepted (source 4 shows) s w = true ∧
    result (source 4 shows) s (basic 21 22 .self (explicitAt (.bound 22) (.bound 21))) =
      .error .mismatch := ⟨rfl,rfl⟩

end Reference.Validity.RestateExamples
