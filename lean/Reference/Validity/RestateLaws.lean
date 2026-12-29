import Reference.Validity.RestateExamples
import Reference.Validity.ContractRequirements

/-! Exact contracts and the boundaries of the one-layer exception.
A separate predicate, a changed argument, a logically equivalent
extra clause and an arithmetic rearrangement all remain distinct. -/
namespace Reference.Validity.RestateLaws
open ContractAlign ContractSyntax ContractExamples
open RestateExamples (source)
open SignatureExamples (atMember)
open EquationCases (binary)

-- spec: gen.trait.contract.restate
def identity (p : Term) : Schema := basic 0 1 (ty 32) (.part p)

-- spec: gen.trait.contract.restate
def equals := app2 1 (.bound 1) (.bound 0)

-- spec: gen.trait.contract.restate
def claim (name i : Nat) := app2 6 equals (.app (.rigid (.name name)) (.bound i))

-- spec: gen.trait.contract.restate
theorem changed :
    let d := identity (claim 8 1)
    result env d (identity (claim 9 1)) = .error .mismatch ∧
    result env d (identity (claim 8 0)) = .error .mismatch ∧
    accepted env d d = true := ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.contract gen.trait.contract.restate
theorem stronger :
    let proposition := app2 10 (.bound 0) (.bound 1)
    let d := identity proposition
    result env d (identity (app2 6 proposition equals)) = .error .mismatch ∧
    result env d (identity (app2 6 proposition proposition)) = .error .mismatch ∧
    result env d {d with fields := d.fields.take 2} = .error .mismatch :=
  ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.contract.restate
def law (rhs : Term) : Schema :=
  ⟨.logical,[0],[],[],[],[⟨.parameter 0,.part (ty 0)⟩,
    ⟨.logicalResult,.part (app2 1 (.bound 0) rhs)⟩]⟩

-- spec: gen.trait.contract.restate
theorem arithmetic :
    let plus := fun k => app2 2 (.bound 0) (.rigid (.number k))
    let three := fun a b => app2 1 (app2 2 (.rigid (.number a)) (.rigid (.number b)))
      (.rigid (.number 3))
    result env (law (plus 1)) (law (.bound 0)) = .error .mismatch ∧
    result env (law (.bound 0)) (law (plus 0)) = .error .mismatch ∧
    result env (identity (app2 6 equals (three 1 2))) (identity (app2 6 equals (three 2 1))) =
      .error .mismatch := ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.contract.restate
theorem other_method :
    let site := atMember 17 ⟨0,2,.direct,binary 1 (.slot 0) (.slot 1)⟩
    let d := identity (app2 17 (.bound 0) (.bound 1))
    let w := identity (app2 18 (.bound 0) (.bound 1))
    result (source 4 site) d w = .error .mismatch ∧
    result env d w = .error .mismatch ∧
    accepted (source 4 site) d (identity (app2 1 (.bound 0) (.bound 1))) = true :=
  ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.contract.restate
theorem kinds :
    let runtime := identity equals
    let logical := {runtime with kind := OverrideContract.Kind.logical}
    result env runtime logical = .error .mismatch ∧
    result env logical runtime = .error .mismatch :=
  ⟨rfl,rfl⟩

-- spec: gen.trait.contract.restate logic.unfold.signature
theorem nested :
    let first := atMember 12 ⟨0,1,.direct,.app (.leaf (.name 13)) (.slot 0)⟩
    let second := atMember 13 ⟨0,1,.direct,.slot 0⟩
    let e := {source 4 first with
      providers := fun i =>
        if i = 12 then some ⟨4,.leaf (.typeName 32),first⟩
        else if i = 13 then some ⟨4,.leaf (.typeName 32),second⟩ else none}
    let each := fun i => identity (.app (.rigid (.name i)) (.bound 0))
    accepted e (each 12) (each 13) = true ∧
    accepted e (each 13) (identity (.bound 0)) = true ∧
    result e (each 12) (identity (.bound 0)) = .error .mismatch :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.RestateLaws
